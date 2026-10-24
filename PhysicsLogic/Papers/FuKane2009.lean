import PhysicsLogic.Framework.BoundaryMajoranaMode
import PhysicsLogic.Framework.ParityResolvedFractionalJosephsonResponse
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Formal Logic of Fu-Kane 2009

This module parses the logic of Liang Fu and C. L. Kane,
*Josephson Current and Noise at a
Superconductor-Quantum Spin Hall Insulator-Superconductor Junction*
(arXiv:0804.4469v1; Physical Review B 79, 161408(R), 2009).

The printed magnetic-gap criterion and combined-gap formula are retained as
value-level propositions. The SSH zero-mode result, Bogoliubov-de Gennes
spectrum, short-junction reduction, parity-protected crossing, bulk
parity-transfer interpretation, transition-rate calculation, and noise
spectrum remain explicit proposition-valued inputs. Lean checks their logical
consequences while preserving the distinction between an imported zero-mode
result, its particle-hole self-conjugacy deduction, the zero-switching
fractional response, finite-temperature equilibration, and a proposed
experiment.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FuKane2009

open PhysicsLogic.Framework

universe u

structure FuKaneTypes where
  Description : Type u
  System : Type u
  Junction : Type u
  Hamiltonian : Type u
  Interface : Type u
  Mode : Type u
  EnergyScale : Type u
  Spectrum : Type u
  State : Type u
  Sector : Type u
  Advance : Type u
  Current : Type u
  Noise : Type u
  Rate : Type u
  Material : Type u
  Regime : Type u

inductive FuKaneTheory where
  | quantumSpinHallJosephsonTheory
deriving DecidableEq, Repr

inductive FuKaneWorld where
  | selectedSQSHISJunction
deriving DecidableEq, Repr

inductive InterfacePhase where
  | superconductingDominated
  | magneticDominated
deriving DecidableEq, Repr

/-- Typed token for Fu and Kane's superconducting/magnetic mass route. -/
inductive FuKaneBoundaryMajoranaDerivation where
  | superconductingMagneticMassInterfaceSSHZeroModeAndBdGSelfConjugacy
deriving DecidableEq, Repr

/-- Typed token for Fu and Kane's parity-anomaly Josephson derivation. -/
inductive FuKaneFractionalJosephsonDerivation where
  | andreevCrossingParityAnomalyAndFixedParityCurrent
deriving DecidableEq, Repr

/--
Selected scalar readout for the superconducting/magnetic mass comparison in
the original author TeX. The readout keeps the printed values without
pretending that Lean has diagonalized the BdG Hamiltonian.
-/
structure MajoranaInterfaceGapFormulaReadout where
  chemicalPotentialValue : Real
  pairingMagnitudeValue : Real
  magneticMassValue : Real
  combinedGapValue : Real

namespace MajoranaInterfaceGapFormulaReadout

/-- The pairing coefficient `Delta_0` is a magnitude. -/
def FormulaDomainAt
    (readout : MajoranaInterfaceGapFormulaReadout) : Prop :=
  0 ≤ readout.pairingMagnitudeValue

/--
Author TeX lines 126-129: `M > mu` is the condition under which the Zeeman
term opens the insulating edge gap.
-/
def MagneticInsulatingConditionAt
    (readout : MajoranaInterfaceGapFormulaReadout) : Prop :=
  readout.chemicalPotentialValue < readout.magneticMassValue

/--
Author TeX lines 132-134: with superconducting and magnetic masses present,
the gap is the smaller of `|Delta_0 + M|` and `|Delta_0 - M|`.
-/
def CombinedGapEquationAt
    (readout : MajoranaInterfaceGapFormulaReadout) : Prop :=
  readout.combinedGapValue =
    min
      (abs (readout.pairingMagnitudeValue + readout.magneticMassValue))
      (abs (readout.pairingMagnitudeValue - readout.magneticMassValue))

/--
Author TeX lines 134-135: on `Delta_0 = |M|`, the selected combined gap
vanishes. The paper's stronger statement that one band is gapless remains a
separate physical calculation output below.
-/
def SingleBandClosingEquationAt
    (readout : MajoranaInterfaceGapFormulaReadout) : Prop :=
  readout.pairingMagnitudeValue = abs readout.magneticMassValue →
    readout.combinedGapValue = 0

def SourceFormulaAt
    (readout : MajoranaInterfaceGapFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.MagneticInsulatingConditionAt ∧
      readout.CombinedGapEquationAt

/--
The printed minimum formula itself forces zero selected gap at the equality
surface, for either sign of the magnetic mass.
-/
theorem combined_gap_formula_forces_single_band_closing
    (readout : MajoranaInterfaceGapFormulaReadout)
    (formula : readout.CombinedGapEquationAt) :
    readout.SingleBandClosingEquationAt := by
  intro critical
  rw [formula, critical]
  rcases le_total 0 readout.magneticMassValue with nonnegative | nonpositive
  · simp [abs_of_nonneg nonnegative]
  · simp [abs_of_nonpos nonpositive]

theorem source_formula_retains_magnetic_criterion_gap_and_closing
    (readout : MajoranaInterfaceGapFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.MagneticInsulatingConditionAt ∧
      readout.CombinedGapEquationAt ∧
        readout.SingleBandClosingEquationAt :=
  ⟨formula.2.1, formula.2.2,
    readout.combined_gap_formula_forces_single_band_closing formula.2.2⟩

namespace Countermodels

def wrongNamedGapReadout : MajoranaInterfaceGapFormulaReadout where
  chemicalPotentialValue := -1
  pairingMagnitudeValue := 0
  magneticMassValue := 0
  combinedGapValue := 1

def NamedCombinedGapCalculationAt
    (readout : MajoranaInterfaceGapFormulaReadout) : Prop :=
  0 ≤ readout.pairingMagnitudeValue ∧
    0 ≤ readout.combinedGapValue ∧
      readout.chemicalPotentialValue < readout.magneticMassValue

/--
A named combined-gap output can hold while the printed minimum formula is
false, so the formula package cannot be replaced by its old label.
-/
theorem named_combined_gap_calculation_does_not_supply_source_formula :
    NamedCombinedGapCalculationAt wrongNamedGapReadout ∧
      ¬wrongNamedGapReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedCombinedGapCalculationAt, wrongNamedGapReadout]
  · intro formulas
    have gapEquation := formulas.2.2
    norm_num [CombinedGapEquationAt, wrongNamedGapReadout] at gapEquation

end Countermodels

end MajoranaInterfaceGapFormulaReadout

/-- Original author-TeX equations (4)-(6) in the short-junction regime. -/
structure ShortJunctionJosephsonFormulaReadout where
  pairingMagnitudeValue : Real
  elementaryChargeValue : Real
  magneticBarrierValue : Real
  chemicalPotentialValue : Real
  junctionLengthValue : Real
  barrierDecayValue : Real
  transmissionProbabilityValue : Real
  andreevEnergyValueAt : Real → Real
  particleHolePartnerEnergyValueAt : Real → Real
  emptyOccupationValue : Nat
  occupiedOccupationValue : Nat
  emptyBranchHamiltonianValueAt : Real → Real
  occupiedBranchHamiltonianValueAt : Real → Real
  positiveBranchCurrentValueAt : Real → Real
  negativeBranchCurrentValueAt : Real → Real

namespace ShortJunctionJosephsonFormulaReadout

def FormulaDomainAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  0 < readout.pairingMagnitudeValue /\
    0 < readout.elementaryChargeValue /\
      0 < readout.transmissionProbabilityValue /\
        readout.transmissionProbabilityValue ≤ 1 /\
          0 ≤ readout.junctionLengthValue

/-- The magnetic-barrier branch has a nonzero real `kappa`. -/
def BarrierDecayEquationAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  0 < readout.barrierDecayValue /\
    readout.barrierDecayValue ^ 2 =
      readout.magneticBarrierValue ^ 2 -
        readout.chemicalPotentialValue ^ 2

/-- Original p. 2: `D = 1 / [1 + (M_0 sinh(kappa L) / kappa)^2]`. -/
def TransmissionEquationAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  readout.transmissionProbabilityValue =
    1 / (1 +
      (readout.magneticBarrierValue *
        Real.sinh (readout.barrierDecayValue * readout.junctionLengthValue) /
          readout.barrierDecayValue) ^ 2)

/-- The transparent `M_0 = 0` limit is separate from division by `kappa`. -/
def PerfectTransmissionLimitAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  readout.magneticBarrierValue = 0 /\
    readout.transmissionProbabilityValue = 1

def TransmissionSourceAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  (readout.BarrierDecayEquationAt /\ readout.TransmissionEquationAt) \/
    readout.PerfectTransmissionLimitAt

/-- Equation (4): `epsilon_0(phi) = sqrt(D) Delta_0 cos(phi / 2)`. -/
def EquationFourAndreevEnergyAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  ∀ phase,
    readout.andreevEnergyValueAt phase =
      Real.sqrt readout.transmissionProbabilityValue *
        readout.pairingMagnitudeValue * Real.cos (phase / 2)

def ParticleHolePartnerEquationAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  ∀ phase,
    readout.particleHolePartnerEnergyValueAt phase =
      -readout.andreevEnergyValueAt phase

/-- Equation (5): `H = epsilon_0(phi) (N_0 - 1 / 2)` for `N_0 = 0,1`. -/
def EquationFiveOccupationHamiltonianAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  readout.emptyOccupationValue = 0 /\
    readout.occupiedOccupationValue = 1 /\
      (∀ phase,
        readout.emptyBranchHamiltonianValueAt phase =
          readout.andreevEnergyValueAt phase *
            ((readout.emptyOccupationValue : Real) - 1 / 2)) /\
        ∀ phase,
          readout.occupiedBranchHamiltonianValueAt phase =
            readout.andreevEnergyValueAt phase *
              ((readout.occupiedOccupationValue : Real) - 1 / 2)

/-- Equation (6): `I_+ = I_0`, `I_- = -I_0`, with the printed factor `1/2`. -/
def EquationSixJosephsonCurrentAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  (∀ phase,
    readout.positiveBranchCurrentValueAt phase =
      1 / 2 * Real.sqrt readout.transmissionProbabilityValue *
        readout.elementaryChargeValue * readout.pairingMagnitudeValue *
          Real.sin (phase / 2)) /\
    ∀ phase,
      readout.negativeBranchCurrentValueAt phase =
        -readout.positiveBranchCurrentValueAt phase

def SpectrumSourceAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.TransmissionSourceAt /\
      readout.EquationFourAndreevEnergyAt /\
        readout.ParticleHolePartnerEquationAt /\
          readout.EquationFiveOccupationHamiltonianAt

def SourceFormulaAt
    (readout : ShortJunctionJosephsonFormulaReadout) : Prop :=
  readout.SpectrumSourceAt /\
    readout.EquationSixJosephsonCurrentAt

theorem magnetic_barrier_transmission_is_positive_and_at_most_one
    (readout : ShortJunctionJosephsonFormulaReadout)
    (barrier : readout.BarrierDecayEquationAt)
    (transmission : readout.TransmissionEquationAt) :
    0 < readout.transmissionProbabilityValue /\
      readout.transmissionProbabilityValue ≤ 1 := by
  have nonzeroDecay : readout.barrierDecayValue ≠ 0 :=
    (ne_of_gt barrier.1)
  rw [transmission]
  have denominatorPositive :
      0 < 1 +
        (readout.magneticBarrierValue *
          Real.sinh (readout.barrierDecayValue * readout.junctionLengthValue) /
            readout.barrierDecayValue) ^ 2 := by
    positivity
  constructor
  · exact one_div_pos.mpr denominatorPositive
  · apply (div_le_iff₀ denominatorPositive).2
    nlinarith [sq_nonneg
      (readout.magneticBarrierValue *
        Real.sinh (readout.barrierDecayValue * readout.junctionLengthValue) /
          readout.barrierDecayValue)]

theorem half_phase_andreev_level_changes_sign_after_two_pi
    (readout : ShortJunctionJosephsonFormulaReadout)
    (energy : readout.EquationFourAndreevEnergyAt)
    (phase : Real) :
    readout.andreevEnergyValueAt (phase + 2 * Real.pi) =
      -readout.andreevEnergyValueAt phase := by
  rw [energy (phase + 2 * Real.pi), energy phase]
  have halfPhase : (phase + 2 * Real.pi) / 2 = phase / 2 + Real.pi := by
    ring
  rw [halfPhase, Real.cos_add_pi]
  ring

theorem half_phase_andreev_level_returns_after_four_pi
    (readout : ShortJunctionJosephsonFormulaReadout)
    (energy : readout.EquationFourAndreevEnergyAt)
    (phase : Real) :
    readout.andreevEnergyValueAt (phase + 4 * Real.pi) =
      readout.andreevEnergyValueAt phase := by
  rw [energy (phase + 4 * Real.pi), energy phase]
  have halfPhase : (phase + 4 * Real.pi) / 2 =
      phase / 2 + 2 * Real.pi := by
    ring
  rw [halfPhase, Real.cos_add_two_pi]

theorem original_andreev_level_crosses_zero_at_pi
    (readout : ShortJunctionJosephsonFormulaReadout)
    (energy : readout.EquationFourAndreevEnergyAt) :
    readout.andreevEnergyValueAt Real.pi = 0 := by
  rw [energy Real.pi, Real.cos_pi_div_two, mul_zero]

theorem occupied_and_empty_energy_branches_exchange_after_two_pi
    (readout : ShortJunctionJosephsonFormulaReadout)
    (energy : readout.EquationFourAndreevEnergyAt)
    (hamiltonian : readout.EquationFiveOccupationHamiltonianAt)
    (phase : Real) :
    readout.emptyBranchHamiltonianValueAt (phase + 2 * Real.pi) =
      readout.occupiedBranchHamiltonianValueAt phase := by
  rw [hamiltonian.2.2.1 _, hamiltonian.2.2.2 _,
    readout.half_phase_andreev_level_changes_sign_after_two_pi energy,
    hamiltonian.1, hamiltonian.2.1]
  norm_num

theorem fixed_parity_current_changes_sign_after_two_pi
    (readout : ShortJunctionJosephsonFormulaReadout)
    (current : readout.EquationSixJosephsonCurrentAt)
    (phase : Real) :
    readout.positiveBranchCurrentValueAt (phase + 2 * Real.pi) =
      -readout.positiveBranchCurrentValueAt phase := by
  rw [current.1 (phase + 2 * Real.pi), current.1 phase]
  have halfPhase : (phase + 2 * Real.pi) / 2 = phase / 2 + Real.pi := by
    ring
  rw [halfPhase, Real.sin_add_pi]
  ring

theorem fixed_parity_current_returns_after_four_pi
    (readout : ShortJunctionJosephsonFormulaReadout)
    (current : readout.EquationSixJosephsonCurrentAt)
    (phase : Real) :
    readout.positiveBranchCurrentValueAt (phase + 4 * Real.pi) =
      readout.positiveBranchCurrentValueAt phase := by
  rw [current.1 (phase + 4 * Real.pi), current.1 phase]
  have halfPhase : (phase + 4 * Real.pi) / 2 =
      phase / 2 + 2 * Real.pi := by
    ring
  rw [halfPhase, Real.sin_add_two_pi]

theorem protected_zero_energy_crossing_retains_nonzero_branch_current
    (readout : ShortJunctionJosephsonFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.andreevEnergyValueAt Real.pi = 0 /\
      0 < readout.positiveBranchCurrentValueAt Real.pi := by
  obtain ⟨⟨domain, _transmission, energy, _partner, _hamiltonian⟩,
    current⟩ := source
  refine ⟨readout.original_andreev_level_crosses_zero_at_pi energy, ?_⟩
  rw [current.1 Real.pi, Real.sin_pi_div_two, mul_one]
  have positiveRoot := Real.sqrt_pos.2 domain.2.2.1
  exact mul_pos (mul_pos (mul_pos (by norm_num) positiveRoot)
    domain.2.1) domain.1

theorem fixed_parity_current_is_not_two_pi_periodic
    (readout : ShortJunctionJosephsonFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.positiveBranchCurrentValueAt (Real.pi + 2 * Real.pi) ≠
      readout.positiveBranchCurrentValueAt Real.pi := by
  have positive :=
    (readout.protected_zero_energy_crossing_retains_nonzero_branch_current
      source).2
  rw [readout.fixed_parity_current_changes_sign_after_two_pi source.2]
  linarith

end ShortJunctionJosephsonFormulaReadout

/-- The two physically distinct activation mechanisms in equation (11). -/
inductive ThermalBathActivationMechanism where
  | thermallyActivatedQuasiparticles
  | twoDimensionalVariableRangeHopping
deriving DecidableEq, Repr

/-- Original equations (7)-(13) at a selected finite-temperature phase. -/
structure ThermalSwitchingNoiseFormulaReadout where
  pairingMagnitudeValue : Real
  temperatureValue : Real
  hoppingTemperatureScaleValue : Real
  bathActivationPrefactorValue : Real
  bathActivationMechanism : ThermalBathActivationMechanism
  selectedPhaseValue : Real
  andreevEnergyValueAt : Real → Real
  branchCurrentMagnitudeValueAt : Real → Real
  firstBathWeightValue : Real
  secondBathWeightValue : Real
  symmetricBathWeightValue : Real
  upwardSwitchingRateValue : Real
  downwardSwitchingRateValue : Real
  relaxationTimeValue : Real
  equilibriumOccupationValue : Real
  equilibriumCurrentValueAt : Real → Real
  noiseSpectrumValueAt : Real → Real
  zeroFrequencyNoiseValue : Real

namespace ThermalSwitchingNoiseFormulaReadout

def FormulaDomainAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  0 < readout.pairingMagnitudeValue /\
    0 < readout.temperatureValue /\
      0 < readout.hoppingTemperatureScaleValue /\
        0 < readout.bathActivationPrefactorValue /\
          0 < readout.symmetricBathWeightValue

noncomputable def selectedHalfThermalEnergy
    (readout : ThermalSwitchingNoiseFormulaReadout) : Real :=
  readout.andreevEnergyValueAt readout.selectedPhaseValue /
    (2 * readout.temperatureValue)

def SymmetricBathWeightsAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  readout.firstBathWeightValue = readout.symmetricBathWeightValue /\
    readout.secondBathWeightValue = readout.symmetricBathWeightValue

/-- Equation (11), retaining both distinct positive-temperature mechanisms. -/
def EquationElevenActivationAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  match readout.bathActivationMechanism with
  | .thermallyActivatedQuasiparticles =>
      readout.symmetricBathWeightValue =
        readout.bathActivationPrefactorValue *
          Real.exp
            (-readout.pairingMagnitudeValue / readout.temperatureValue)
  | .twoDimensionalVariableRangeHopping =>
      readout.symmetricBathWeightValue =
        readout.bathActivationPrefactorValue *
          Real.exp
            (-(readout.hoppingTemperatureScaleValue /
              readout.temperatureValue) ^ ((1 : Real) / 3))

/-- Equation (9): separate occupation-increasing and occupation-decreasing rates. -/
def EquationNineSwitchingRatesAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  readout.upwardSwitchingRateValue =
      Real.exp (-readout.selectedHalfThermalEnergy) *
        (readout.firstBathWeightValue *
            Real.exp readout.selectedHalfThermalEnergy +
          readout.secondBathWeightValue *
            Real.exp (-readout.selectedHalfThermalEnergy)) /\
    readout.downwardSwitchingRateValue =
      Real.exp readout.selectedHalfThermalEnergy *
        (readout.firstBathWeightValue *
            Real.exp readout.selectedHalfThermalEnergy +
          readout.secondBathWeightValue *
            Real.exp (-readout.selectedHalfThermalEnergy))

/-- Equation (7): the long-time thermal current, for every phase. -/
def EquationSevenThermalCurrentAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  ∀ phase,
    readout.equilibriumCurrentValueAt phase =
      readout.branchCurrentMagnitudeValueAt phase *
        Real.tanh
          (readout.andreevEnergyValueAt phase /
            (2 * readout.temperatureValue))

def EquilibriumOccupationFormulaAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  readout.equilibriumOccupationValue =
    1 / (1 +
      Real.exp
        (readout.andreevEnergyValueAt readout.selectedPhaseValue /
          readout.temperatureValue))

/-- Kinetic equation: `tau^-1 = tau_+^-1 + tau_-^-1`. -/
def KineticRelaxationFormulaAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  readout.relaxationTimeValue =
    1 /
      (readout.upwardSwitchingRateValue +
        readout.downwardSwitchingRateValue)

/-- Equation (12), including the Lorentzian frequency denominator. -/
def EquationTwelveNoiseSpectrumAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  ∀ frequency,
    readout.noiseSpectrumValueAt frequency =
      (4 *
        readout.branchCurrentMagnitudeValueAt readout.selectedPhaseValue ^ 2 /
          Real.cosh readout.selectedHalfThermalEnergy ^ 2) *
        (readout.relaxationTimeValue /
          (1 + frequency ^ 2 * readout.relaxationTimeValue ^ 2))

def ZeroFrequencyReadoutAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  readout.zeroFrequencyNoiseValue = readout.noiseSpectrumValueAt 0

/-- Equation (13), derived below rather than assumed as another source premise. -/
def EquationThirteenZeroFrequencyNoiseAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  readout.zeroFrequencyNoiseValue =
    readout.branchCurrentMagnitudeValueAt readout.selectedPhaseValue ^ 2 /
      (readout.symmetricBathWeightValue *
        Real.cosh readout.selectedHalfThermalEnergy ^ 4)

def MatchesShortJunctionAt
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (junction : ShortJunctionJosephsonFormulaReadout) : Prop :=
  (∀ phase,
    readout.andreevEnergyValueAt phase =
      junction.andreevEnergyValueAt phase) /\
    ∀ phase,
      readout.branchCurrentMagnitudeValueAt phase =
        junction.positiveBranchCurrentValueAt phase

def SourceFormulaAt
    (readout : ThermalSwitchingNoiseFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.SymmetricBathWeightsAt /\
      readout.EquationElevenActivationAt /\
        readout.EquationNineSwitchingRatesAt /\
          readout.EquationSevenThermalCurrentAt /\
            readout.EquilibriumOccupationFormulaAt /\
              readout.KineticRelaxationFormulaAt /\
                readout.EquationTwelveNoiseSpectrumAt /\
                  readout.ZeroFrequencyReadoutAt

theorem symmetric_switching_rates_give_printed_cosh_relaxation_rate
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (symmetric : readout.SymmetricBathWeightsAt)
    (rates : readout.EquationNineSwitchingRatesAt) :
    readout.upwardSwitchingRateValue + readout.downwardSwitchingRateValue =
      4 * readout.symmetricBathWeightValue *
        Real.cosh readout.selectedHalfThermalEnergy ^ 2 := by
  rw [rates.1, rates.2, symmetric.1, symmetric.2, Real.cosh_eq]
  ring

theorem symmetric_positive_bath_has_positive_switching_rates
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (symmetric : readout.SymmetricBathWeightsAt)
    (rates : readout.EquationNineSwitchingRatesAt) :
    0 < readout.upwardSwitchingRateValue /\
      0 < readout.downwardSwitchingRateValue := by
  rw [rates.1, rates.2, symmetric.1, symmetric.2]
  have bathPositive := domain.2.2.2.2
  have positiveExponent := Real.exp_pos readout.selectedHalfThermalEnergy
  have negativeExponent := Real.exp_pos (-readout.selectedHalfThermalEnergy)
  constructor <;> positivity

theorem switching_rates_satisfy_printed_detailed_balance
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (rates : readout.EquationNineSwitchingRatesAt) :
    readout.upwardSwitchingRateValue *
        Real.exp
          (readout.andreevEnergyValueAt readout.selectedPhaseValue /
            readout.temperatureValue) =
      readout.downwardSwitchingRateValue := by
  let halfEnergy := readout.selectedHalfThermalEnergy
  have doubleEnergy :
      readout.andreevEnergyValueAt readout.selectedPhaseValue /
          readout.temperatureValue = halfEnergy + halfEnergy := by
    dsimp [halfEnergy, selectedHalfThermalEnergy]
    field_simp [ne_of_gt domain.2.1]
    ring
  have inverseExponents :
      Real.exp (-halfEnergy) * Real.exp halfEnergy = 1 := by
    rw [← Real.exp_add]
    simp
  rw [rates.1, rates.2, doubleEnergy, Real.exp_add]
  change
    (Real.exp (-halfEnergy) *
      (readout.firstBathWeightValue * Real.exp halfEnergy +
        readout.secondBathWeightValue * Real.exp (-halfEnergy))) *
        (Real.exp halfEnergy * Real.exp halfEnergy) =
      Real.exp halfEnergy *
        (readout.firstBathWeightValue * Real.exp halfEnergy +
          readout.secondBathWeightValue * Real.exp (-halfEnergy))
  calc
    _ = (Real.exp (-halfEnergy) * Real.exp halfEnergy) *
        (Real.exp halfEnergy *
          (readout.firstBathWeightValue * Real.exp halfEnergy +
            readout.secondBathWeightValue * Real.exp (-halfEnergy))) := by
      ring
    _ = _ := by rw [inverseExponents, one_mul]

theorem thermal_quasiparticle_activation_is_strictly_suppressed
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (mechanism : readout.bathActivationMechanism =
      .thermallyActivatedQuasiparticles)
    (activation : readout.EquationElevenActivationAt) :
    readout.symmetricBathWeightValue <
      readout.bathActivationPrefactorValue := by
  unfold EquationElevenActivationAt at activation
  rw [mechanism] at activation
  have exponentNegative :
      -readout.pairingMagnitudeValue / readout.temperatureValue < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr domain.1) domain.2.1
  have exponentialLessThanOne :=
    Real.exp_lt_one_iff.mpr exponentNegative
  rw [activation]
  have differencePositive :=
    mul_pos domain.2.2.2.1 (sub_pos.mpr exponentialLessThanOne)
  nlinarith

theorem two_dimensional_hopping_activation_is_strictly_suppressed
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (mechanism : readout.bathActivationMechanism =
      .twoDimensionalVariableRangeHopping)
    (activation : readout.EquationElevenActivationAt) :
    readout.symmetricBathWeightValue <
      readout.bathActivationPrefactorValue := by
  unfold EquationElevenActivationAt at activation
  rw [mechanism] at activation
  have scalePositive :
      0 < readout.hoppingTemperatureScaleValue /
        readout.temperatureValue :=
    div_pos domain.2.2.1 domain.2.1
  have rootPositive := Real.rpow_pos_of_pos scalePositive ((1 : Real) / 3)
  have exponentialLessThanOne :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr rootPositive)
  rw [activation]
  have differencePositive :=
    mul_pos domain.2.2.2.1 (sub_pos.mpr exponentialLessThanOne)
  nlinarith

theorem positive_temperature_equilibrium_occupation_is_between_zero_and_one
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (occupation : readout.EquilibriumOccupationFormulaAt) :
    0 < readout.equilibriumOccupationValue /\
      readout.equilibriumOccupationValue < 1 := by
  rw [occupation]
  have exponentialPositive :=
    Real.exp_pos
      (readout.andreevEnergyValueAt readout.selectedPhaseValue /
        readout.temperatureValue)
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    linarith

theorem equation_twelve_and_kinetic_relaxation_give_equation_thirteen
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.EquationThirteenZeroFrequencyNoiseAt := by
  obtain ⟨domain, symmetric, _activation, rates, _thermalCurrent,
    _occupation, relaxation, noise, zeroReadout⟩ := source
  have coshPositive := Real.cosh_pos readout.selectedHalfThermalEnergy
  have bathPositive := domain.2.2.2.2
  have rateSum :=
    readout.symmetric_switching_rates_give_printed_cosh_relaxation_rate
      symmetric rates
  unfold EquationThirteenZeroFrequencyNoiseAt
  rw [zeroReadout, noise 0, relaxation, rateSum]
  have nonzeroBath : readout.symmetricBathWeightValue ≠ 0 :=
    ne_of_gt bathPositive
  have nonzeroCosh : Real.cosh readout.selectedHalfThermalEnergy ≠ 0 :=
    ne_of_gt coshPositive
  field_simp [nonzeroBath, nonzeroCosh]
  ring

theorem nonzero_branch_current_gives_strictly_positive_zero_frequency_noise
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (source : readout.SourceFormulaAt)
    (currentNonzero :
      readout.branchCurrentMagnitudeValueAt readout.selectedPhaseValue ≠ 0) :
    0 < readout.zeroFrequencyNoiseValue := by
  rw [readout.equation_twelve_and_kinetic_relaxation_give_equation_thirteen
    source]
  have bathPositive := source.1.2.2.2.2
  have coshPositive := Real.cosh_pos readout.selectedHalfThermalEnergy
  exact div_pos (sq_pos_of_ne_zero currentNonzero)
    (mul_pos bathPositive (pow_pos coshPositive 4))

theorem zero_energy_crossing_simplifies_zero_frequency_noise
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (source : readout.SourceFormulaAt)
    (crossing :
      readout.andreevEnergyValueAt readout.selectedPhaseValue = 0) :
    readout.zeroFrequencyNoiseValue =
      readout.branchCurrentMagnitudeValueAt readout.selectedPhaseValue ^ 2 /
        readout.symmetricBathWeightValue := by
  have zeroNoise :=
    readout.equation_twelve_and_kinetic_relaxation_give_equation_thirteen
      source
  unfold EquationThirteenZeroFrequencyNoiseAt at zeroNoise
  unfold selectedHalfThermalEnergy at zeroNoise
  rw [crossing, zero_div, Real.cosh_zero] at zeroNoise
  simpa using zeroNoise

theorem thermal_equilibrium_current_is_two_pi_periodic
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (junction : ShortJunctionJosephsonFormulaReadout)
    (source : junction.SourceFormulaAt)
    (thermal : readout.EquationSevenThermalCurrentAt)
    (matching : readout.MatchesShortJunctionAt junction)
    (phase : Real) :
    readout.equilibriumCurrentValueAt (phase + 2 * Real.pi) =
      readout.equilibriumCurrentValueAt phase := by
  rw [thermal (phase + 2 * Real.pi), thermal phase,
    matching.1 (phase + 2 * Real.pi), matching.1 phase,
    matching.2 (phase + 2 * Real.pi), matching.2 phase,
    junction.half_phase_andreev_level_changes_sign_after_two_pi
      source.1.2.2.1,
    junction.fixed_parity_current_changes_sign_after_two_pi source.2,
    neg_div, Real.tanh_neg]
  ring

theorem thermal_equilibrium_current_vanishes_at_protected_crossing
    (readout : ThermalSwitchingNoiseFormulaReadout)
    (junction : ShortJunctionJosephsonFormulaReadout)
    (source : junction.SourceFormulaAt)
    (thermal : readout.EquationSevenThermalCurrentAt)
    (matching : readout.MatchesShortJunctionAt junction) :
    readout.equilibriumCurrentValueAt Real.pi = 0 /\
      0 < junction.positiveBranchCurrentValueAt Real.pi := by
  have crossing :=
    junction.protected_zero_energy_crossing_retains_nonzero_branch_current
      source
  constructor
  · rw [thermal Real.pi, matching.1 Real.pi, crossing.1, zero_div,
      Real.tanh_zero, mul_zero]
  · exact crossing.2

end ThermalSwitchingNoiseFormulaReadout

namespace SourceFormulaCountermodels

open ShortJunctionJosephsonFormulaReadout

/-- Perfect transmission with `Delta_0 = 2`, unit charge, and one Andreev pair. -/
noncomputable def physicalTransparentShortJunctionReadout :
    ShortJunctionJosephsonFormulaReadout where
  pairingMagnitudeValue := 2
  elementaryChargeValue := 1
  magneticBarrierValue := 0
  chemicalPotentialValue := 0
  junctionLengthValue := 0
  barrierDecayValue := 0
  transmissionProbabilityValue := 1
  andreevEnergyValueAt := fun phase => 2 * Real.cos (phase / 2)
  particleHolePartnerEnergyValueAt := fun phase =>
    -(2 * Real.cos (phase / 2))
  emptyOccupationValue := 0
  occupiedOccupationValue := 1
  emptyBranchHamiltonianValueAt := fun phase => -Real.cos (phase / 2)
  occupiedBranchHamiltonianValueAt := fun phase => Real.cos (phase / 2)
  positiveBranchCurrentValueAt := fun phase => Real.sin (phase / 2)
  negativeBranchCurrentValueAt := fun phase => -Real.sin (phase / 2)

theorem transparent_short_junction_realizes_original_equations_four_to_six :
    physicalTransparentShortJunctionReadout.SourceFormulaAt /\
      physicalTransparentShortJunctionReadout.transmissionProbabilityValue = 1 /\
        physicalTransparentShortJunctionReadout.andreevEnergyValueAt 0 = 2 /\
          physicalTransparentShortJunctionReadout.andreevEnergyValueAt Real.pi = 0 /\
            physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt
                Real.pi = 1 := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, Or.inr ?_, ?_, ?_, ?_⟩, ?_⟩
    · norm_num [FormulaDomainAt, physicalTransparentShortJunctionReadout]
    · norm_num [PerfectTransmissionLimitAt,
        physicalTransparentShortJunctionReadout]
    · intro phase
      norm_num [physicalTransparentShortJunctionReadout]
    · intro phase
      rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · intro phase
        simp [physicalTransparentShortJunctionReadout]
        ring
      · intro phase
        simp [physicalTransparentShortJunctionReadout]
        ring
    · constructor
      · intro phase
        norm_num [physicalTransparentShortJunctionReadout]
      · intro phase
        rfl
  · norm_num [physicalTransparentShortJunctionReadout]
    exact Real.cos_zero
  · norm_num [physicalTransparentShortJunctionReadout, Real.cos_pi_div_two]
  · norm_num [physicalTransparentShortJunctionReadout, Real.sin_pi_div_two]

theorem transparent_junction_has_protected_crossing_and_four_pi_branch :
    physicalTransparentShortJunctionReadout.andreevEnergyValueAt Real.pi = 0 /\
      physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt
          Real.pi = 1 /\
        physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt
            (Real.pi + 2 * Real.pi) = -1 /\
          physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt
              (Real.pi + 4 * Real.pi) = 1 := by
  have physical :=
    transparent_short_junction_realizes_original_equations_four_to_six
  refine ⟨physical.2.2.2.1, physical.2.2.2.2, ?_, ?_⟩
  · rw [physicalTransparentShortJunctionReadout
      |>.fixed_parity_current_changes_sign_after_two_pi physical.1.2,
      physical.2.2.2.2]
  · rw [physicalTransparentShortJunctionReadout
      |>.fixed_parity_current_returns_after_four_pi physical.1.2,
      physical.2.2.2.2]

noncomputable def magneticBarrierTransmissionValue : Real :=
  1 / (1 + Real.sinh 1 ^ 2)

/-- A real nonzero magnetic decay length gives genuinely subunit transmission. -/
noncomputable def physicalMagneticBarrierShortJunctionReadout :
    ShortJunctionJosephsonFormulaReadout where
  pairingMagnitudeValue := 2
  elementaryChargeValue := 1
  magneticBarrierValue := 1
  chemicalPotentialValue := 0
  junctionLengthValue := 1
  barrierDecayValue := 1
  transmissionProbabilityValue := magneticBarrierTransmissionValue
  andreevEnergyValueAt := fun phase =>
    Real.sqrt magneticBarrierTransmissionValue * 2 * Real.cos (phase / 2)
  particleHolePartnerEnergyValueAt := fun phase =>
    -(Real.sqrt magneticBarrierTransmissionValue * 2 * Real.cos (phase / 2))
  emptyOccupationValue := 0
  occupiedOccupationValue := 1
  emptyBranchHamiltonianValueAt := fun phase =>
    -(Real.sqrt magneticBarrierTransmissionValue * Real.cos (phase / 2))
  occupiedBranchHamiltonianValueAt := fun phase =>
    Real.sqrt magneticBarrierTransmissionValue * Real.cos (phase / 2)
  positiveBranchCurrentValueAt := fun phase =>
    Real.sqrt magneticBarrierTransmissionValue * Real.sin (phase / 2)
  negativeBranchCurrentValueAt := fun phase =>
    -(Real.sqrt magneticBarrierTransmissionValue * Real.sin (phase / 2))

theorem magnetic_barrier_realizes_original_subunit_transmission_and_crossing :
    physicalMagneticBarrierShortJunctionReadout.SourceFormulaAt /\
      0 < physicalMagneticBarrierShortJunctionReadout.transmissionProbabilityValue /\
        physicalMagneticBarrierShortJunctionReadout.transmissionProbabilityValue < 1 /\
          physicalMagneticBarrierShortJunctionReadout.andreevEnergyValueAt Real.pi = 0 /\
            0 < physicalMagneticBarrierShortJunctionReadout.positiveBranchCurrentValueAt
              Real.pi := by
  have barrier :
      physicalMagneticBarrierShortJunctionReadout.BarrierDecayEquationAt := by
    norm_num [BarrierDecayEquationAt,
      physicalMagneticBarrierShortJunctionReadout]
  have transmission :
      physicalMagneticBarrierShortJunctionReadout.TransmissionEquationAt := by
    norm_num [TransmissionEquationAt,
      physicalMagneticBarrierShortJunctionReadout,
      magneticBarrierTransmissionValue]
  have probability :=
    physicalMagneticBarrierShortJunctionReadout
      |>.magnetic_barrier_transmission_is_positive_and_at_most_one
        barrier transmission
  have strictProbability :
      physicalMagneticBarrierShortJunctionReadout.transmissionProbabilityValue < 1 := by
    change 1 / (1 + Real.sinh 1 ^ 2) < 1
    have sinhPositive : 0 < Real.sinh 1 := by positivity
    have denominatorPositive : 0 < 1 + Real.sinh 1 ^ 2 := by positivity
    apply (div_lt_iff₀ denominatorPositive).2
    nlinarith [sq_pos_of_pos sinhPositive]
  have source : physicalMagneticBarrierShortJunctionReadout.SourceFormulaAt := by
    refine ⟨⟨?_, Or.inl ⟨barrier, transmission⟩, ?_, ?_, ?_⟩, ?_⟩
    · exact ⟨by norm_num [physicalMagneticBarrierShortJunctionReadout],
        by norm_num [physicalMagneticBarrierShortJunctionReadout],
        probability.1, probability.2,
        by norm_num [physicalMagneticBarrierShortJunctionReadout]⟩
    · intro phase
      rfl
    · intro phase
      rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · intro phase
        simp [physicalMagneticBarrierShortJunctionReadout]
        ring
      · intro phase
        simp [physicalMagneticBarrierShortJunctionReadout]
        ring
    · constructor
      · intro phase
        change
          Real.sqrt magneticBarrierTransmissionValue * Real.sin (phase / 2) =
            (1 / 2 : Real) * Real.sqrt magneticBarrierTransmissionValue *
              1 * 2 * Real.sin (phase / 2)
        ring
      · intro phase
        rfl
  have crossing :=
    physicalMagneticBarrierShortJunctionReadout
      |>.protected_zero_energy_crossing_retains_nonzero_branch_current source
  exact ⟨source, probability.1, strictProbability, crossing.1, crossing.2⟩

/-- At the protected crossing, a quasiparticle bath with `w = 1` has `S(0) = 1`. -/
noncomputable def physicalThermalQuasiparticleNoiseReadout :
    ThermalSwitchingNoiseFormulaReadout where
  pairingMagnitudeValue := 2
  temperatureValue := 1
  hoppingTemperatureScaleValue := 1
  bathActivationPrefactorValue := Real.exp 2
  bathActivationMechanism := .thermallyActivatedQuasiparticles
  selectedPhaseValue := Real.pi
  andreevEnergyValueAt :=
    physicalTransparentShortJunctionReadout.andreevEnergyValueAt
  branchCurrentMagnitudeValueAt :=
    physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt
  firstBathWeightValue := 1
  secondBathWeightValue := 1
  symmetricBathWeightValue := 1
  upwardSwitchingRateValue := 2
  downwardSwitchingRateValue := 2
  relaxationTimeValue := 1 / 4
  equilibriumOccupationValue := 1 / 2
  equilibriumCurrentValueAt := fun phase =>
    physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt phase *
      Real.tanh
        (physicalTransparentShortJunctionReadout.andreevEnergyValueAt phase / 2)
  noiseSpectrumValueAt := fun frequency =>
    1 / (1 + frequency ^ 2 / 16)
  zeroFrequencyNoiseValue := 1

theorem thermal_quasiparticle_source_realizes_original_rates_and_noise :
    physicalThermalQuasiparticleNoiseReadout.SourceFormulaAt /\
      physicalThermalQuasiparticleNoiseReadout.MatchesShortJunctionAt
          physicalTransparentShortJunctionReadout /\
        physicalThermalQuasiparticleNoiseReadout.upwardSwitchingRateValue = 2 /\
          physicalThermalQuasiparticleNoiseReadout.downwardSwitchingRateValue = 2 /\
            physicalThermalQuasiparticleNoiseReadout.relaxationTimeValue = 1 / 4 /\
              physicalThermalQuasiparticleNoiseReadout.zeroFrequencyNoiseValue = 1 := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [ThermalSwitchingNoiseFormulaReadout.FormulaDomainAt,
      physicalThermalQuasiparticleNoiseReadout]
    exact ⟨by norm_num, by norm_num, by norm_num, Real.exp_pos 2, by norm_num⟩
  · norm_num [ThermalSwitchingNoiseFormulaReadout.SymmetricBathWeightsAt,
      physicalThermalQuasiparticleNoiseReadout]
  · change (1 : Real) = Real.exp 2 * Real.exp (-(2 : Real) / 1)
    rw [div_one, ← Real.exp_add]
    simp
  · norm_num [ThermalSwitchingNoiseFormulaReadout.EquationNineSwitchingRatesAt,
      ThermalSwitchingNoiseFormulaReadout.selectedHalfThermalEnergy,
      physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout, Real.cos_pi_div_two]
  · intro phase
    change
      physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt phase *
          Real.tanh
            (physicalTransparentShortJunctionReadout.andreevEnergyValueAt phase / 2) =
        physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt phase *
          Real.tanh
            (physicalTransparentShortJunctionReadout.andreevEnergyValueAt phase /
              (2 * 1))
    ring_nf
  · norm_num [ThermalSwitchingNoiseFormulaReadout.EquilibriumOccupationFormulaAt,
      physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout, Real.cos_pi_div_two]
  · norm_num [ThermalSwitchingNoiseFormulaReadout.KineticRelaxationFormulaAt,
      physicalThermalQuasiparticleNoiseReadout]
  · intro frequency
    dsimp [physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout,
      ThermalSwitchingNoiseFormulaReadout.selectedHalfThermalEnergy]
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [Real.cosh_zero]
    ring
  · simp [ThermalSwitchingNoiseFormulaReadout.ZeroFrequencyReadoutAt,
      physicalThermalQuasiparticleNoiseReadout]

/-- A slower two-dimensional hopping bath has `w = 1/2` and twice the noise. -/
noncomputable def physicalVariableRangeHoppingNoiseReadout :
    ThermalSwitchingNoiseFormulaReadout :=
  { physicalThermalQuasiparticleNoiseReadout with
    bathActivationPrefactorValue := Real.exp 1 / 2
    bathActivationMechanism := .twoDimensionalVariableRangeHopping
    firstBathWeightValue := 1 / 2
    secondBathWeightValue := 1 / 2
    symmetricBathWeightValue := 1 / 2
    upwardSwitchingRateValue := 1
    downwardSwitchingRateValue := 1
    relaxationTimeValue := 1 / 2
    noiseSpectrumValueAt := fun frequency =>
      2 / (1 + frequency ^ 2 / 4)
    zeroFrequencyNoiseValue := 2 }

theorem variable_range_hopping_source_realizes_distinct_activation_and_noise :
    physicalVariableRangeHoppingNoiseReadout.SourceFormulaAt /\
      physicalVariableRangeHoppingNoiseReadout.MatchesShortJunctionAt
          physicalTransparentShortJunctionReadout /\
        physicalVariableRangeHoppingNoiseReadout.symmetricBathWeightValue = 1 / 2 /\
          physicalVariableRangeHoppingNoiseReadout.upwardSwitchingRateValue = 1 /\
            physicalVariableRangeHoppingNoiseReadout.downwardSwitchingRateValue = 1 /\
              physicalVariableRangeHoppingNoiseReadout.relaxationTimeValue = 1 / 2 /\
                physicalVariableRangeHoppingNoiseReadout.zeroFrequencyNoiseValue = 2 := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [ThermalSwitchingNoiseFormulaReadout.FormulaDomainAt,
      physicalVariableRangeHoppingNoiseReadout,
      physicalThermalQuasiparticleNoiseReadout]
    exact ⟨by norm_num, by norm_num, by norm_num,
      by positivity, by norm_num⟩
  · norm_num [ThermalSwitchingNoiseFormulaReadout.SymmetricBathWeightsAt,
      physicalVariableRangeHoppingNoiseReadout]
  · have inverse : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      simp
    norm_num [ThermalSwitchingNoiseFormulaReadout.EquationElevenActivationAt,
      physicalVariableRangeHoppingNoiseReadout,
      physicalThermalQuasiparticleNoiseReadout]
    nlinarith [inverse]
  · norm_num [ThermalSwitchingNoiseFormulaReadout.EquationNineSwitchingRatesAt,
      ThermalSwitchingNoiseFormulaReadout.selectedHalfThermalEnergy,
      physicalVariableRangeHoppingNoiseReadout,
      physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout, Real.cos_pi_div_two]
  · intro phase
    change
      physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt phase *
          Real.tanh
            (physicalTransparentShortJunctionReadout.andreevEnergyValueAt phase / 2) =
        physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt phase *
          Real.tanh
            (physicalTransparentShortJunctionReadout.andreevEnergyValueAt phase /
              (2 * 1))
    ring_nf
  · norm_num [ThermalSwitchingNoiseFormulaReadout.EquilibriumOccupationFormulaAt,
      physicalVariableRangeHoppingNoiseReadout,
      physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout, Real.cos_pi_div_two]
  · norm_num [ThermalSwitchingNoiseFormulaReadout.KineticRelaxationFormulaAt,
      physicalVariableRangeHoppingNoiseReadout]
  · intro frequency
    dsimp [physicalVariableRangeHoppingNoiseReadout,
      physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout,
      ThermalSwitchingNoiseFormulaReadout.selectedHalfThermalEnergy]
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [Real.cosh_zero]
    ring
  · simp [ThermalSwitchingNoiseFormulaReadout.ZeroFrequencyReadoutAt,
      physicalVariableRangeHoppingNoiseReadout]

theorem slower_hopping_switching_doubles_zero_frequency_noise :
    physicalVariableRangeHoppingNoiseReadout.symmetricBathWeightValue =
        physicalThermalQuasiparticleNoiseReadout.symmetricBathWeightValue / 2 /\
      physicalVariableRangeHoppingNoiseReadout.zeroFrequencyNoiseValue =
        2 * physicalThermalQuasiparticleNoiseReadout.zeroFrequencyNoiseValue := by
  norm_num [physicalVariableRangeHoppingNoiseReadout,
    physicalThermalQuasiparticleNoiseReadout]

theorem thermal_equilibrium_has_two_pi_period_while_fixed_parity_has_four_pi :
    (∀ phase,
      physicalThermalQuasiparticleNoiseReadout.equilibriumCurrentValueAt
          (phase + 2 * Real.pi) =
        physicalThermalQuasiparticleNoiseReadout.equilibriumCurrentValueAt phase) /\
      physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt
          (Real.pi + 2 * Real.pi) ≠
        physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt Real.pi /\
        physicalThermalQuasiparticleNoiseReadout.equilibriumCurrentValueAt Real.pi = 0 /\
          physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt Real.pi = 1 := by
  have junction :=
    transparent_short_junction_realizes_original_equations_four_to_six
  have thermal := thermal_quasiparticle_source_realizes_original_rates_and_noise
  refine ⟨?_, ?_, ?_, junction.2.2.2.2⟩
  · intro phase
    exact physicalThermalQuasiparticleNoiseReadout
      |>.thermal_equilibrium_current_is_two_pi_periodic
        physicalTransparentShortJunctionReadout junction.1
        thermal.1.2.2.2.2.1 thermal.2.1 phase
  · exact physicalTransparentShortJunctionReadout
      |>.fixed_parity_current_is_not_two_pi_periodic junction.1
  · exact (physicalThermalQuasiparticleNoiseReadout
      |>.thermal_equilibrium_current_vanishes_at_protected_crossing
        physicalTransparentShortJunctionReadout junction.1
        thermal.1.2.2.2.2.1 thermal.2.1).1

theorem thermal_noise_is_lorentz_suppressed_at_finite_frequency :
    physicalThermalQuasiparticleNoiseReadout.noiseSpectrumValueAt 0 = 1 /\
      physicalThermalQuasiparticleNoiseReadout.noiseSpectrumValueAt 4 = 1 / 2 := by
  constructor
  · simp [physicalThermalQuasiparticleNoiseReadout]
  · simp [physicalThermalQuasiparticleNoiseReadout]
    norm_num
    exact one_add_one_eq_two

/-- Matching the zero-phase energy does not permit replacing `cos(phi/2)`. -/
noncomputable def wrongFullPhaseAndreevSpectrum :
    ShortJunctionJosephsonFormulaReadout :=
  { physicalTransparentShortJunctionReadout with
    andreevEnergyValueAt := fun phase => 2 * Real.cos phase
    particleHolePartnerEnergyValueAt := fun phase => -(2 * Real.cos phase)
    emptyBranchHamiltonianValueAt := fun phase => -Real.cos phase
    occupiedBranchHamiltonianValueAt := fun phase => Real.cos phase }

theorem full_phase_spectrum_matches_zero_phase_but_not_original_equation_four :
    wrongFullPhaseAndreevSpectrum.andreevEnergyValueAt 0 = 2 /\
      ¬wrongFullPhaseAndreevSpectrum.SpectrumSourceAt := by
  constructor
  · simp [wrongFullPhaseAndreevSpectrum]
  · intro source
    have energy := source.2.2.1 Real.pi
    norm_num [wrongFullPhaseAndreevSpectrum,
      physicalTransparentShortJunctionReadout, Real.cos_pi,
      Real.cos_pi_div_two] at energy

/-- The Andreev spectrum does not determine an incorrectly doubled current. -/
noncomputable def wrongMissingHalfCurrentFactor :
    ShortJunctionJosephsonFormulaReadout :=
  { physicalTransparentShortJunctionReadout with
    positiveBranchCurrentValueAt := fun phase => 2 * Real.sin (phase / 2)
    negativeBranchCurrentValueAt := fun phase => -(2 * Real.sin (phase / 2)) }

theorem correct_spectrum_does_not_allow_missing_half_josephson_current_factor :
    wrongMissingHalfCurrentFactor.SpectrumSourceAt /\
      ¬wrongMissingHalfCurrentFactor.SourceFormulaAt := by
  constructor
  · exact transparent_short_junction_realizes_original_equations_four_to_six.1.1
  · intro source
    have current := source.2.1 Real.pi
    norm_num [wrongMissingHalfCurrentFactor,
      physicalTransparentShortJunctionReadout, Real.sin_pi_div_two] at current

/-- Dropping the `-1/2` vacuum shift changes both occupation energies. -/
noncomputable def wrongUnshiftedOccupationHamiltonian :
    ShortJunctionJosephsonFormulaReadout :=
  { physicalTransparentShortJunctionReadout with
    emptyBranchHamiltonianValueAt := fun _ => 0
    occupiedBranchHamiltonianValueAt := fun phase =>
      2 * Real.cos (phase / 2) }

theorem correct_andreev_energy_does_not_allow_unshifted_occupation_hamiltonian :
    wrongUnshiftedOccupationHamiltonian.EquationFourAndreevEnergyAt /\
      ¬wrongUnshiftedOccupationHamiltonian.SpectrumSourceAt := by
  constructor
  · exact transparent_short_junction_realizes_original_equations_four_to_six
      |>.1.1.2.2.1
  · intro source
    have empty := source.2.2.2.2.2.2.1 0
    norm_num [wrongUnshiftedOccupationHamiltonian,
      physicalTransparentShortJunctionReadout] at empty
    exact one_ne_zero (Real.cos_zero.symm.trans empty)

/-- An avoided crossing cannot satisfy the paper's exact half-phase spectrum. -/
noncomputable def avoidedCrossingHalfPhaseReadout :
    ShortJunctionJosephsonFormulaReadout :=
  { physicalTransparentShortJunctionReadout with
    andreevEnergyValueAt := fun phase => 2 * Real.cos (phase / 2) + 1 }

theorem avoided_crossing_is_not_the_protected_original_andreev_spectrum :
    avoidedCrossingHalfPhaseReadout.andreevEnergyValueAt Real.pi = 1 /\
      ¬avoidedCrossingHalfPhaseReadout.EquationFourAndreevEnergyAt := by
  constructor
  · simp [avoidedCrossingHalfPhaseReadout, Real.cos_pi_div_two]
  · intro source
    have energy := source Real.pi
    norm_num [avoidedCrossingHalfPhaseReadout,
      physicalTransparentShortJunctionReadout, Real.cos_pi_div_two] at energy

/-- A nonzero finite magnetic barrier cannot also have perfect transmission. -/
noncomputable def wrongBarrierTransparencyReadout :
    ShortJunctionJosephsonFormulaReadout :=
  { physicalMagneticBarrierShortJunctionReadout with
    transmissionProbabilityValue := 1 }

theorem nonzero_magnetic_barrier_does_not_admit_perfect_transmission :
    wrongBarrierTransparencyReadout.BarrierDecayEquationAt /\
      ¬wrongBarrierTransparencyReadout.TransmissionSourceAt := by
  constructor
  · norm_num [ShortJunctionJosephsonFormulaReadout.BarrierDecayEquationAt,
      wrongBarrierTransparencyReadout,
      physicalMagneticBarrierShortJunctionReadout]
  · intro source
    rcases source with ⟨_decay, transmission⟩ | transparent
    · change (1 : Real) = 1 / (1 + (1 * Real.sinh (1 * 1) / 1) ^ 2)
        at transmission
      simp only [one_mul, div_one] at transmission
      have strict :=
        magnetic_barrier_realizes_original_subunit_transmission_and_crossing
          |>.2.2.1
      change magneticBarrierTransmissionValue < 1 at strict
      change (1 : Real) = magneticBarrierTransmissionValue at transmission
      linarith
    · have barrier := transparent.1
      norm_num [wrongBarrierTransparencyReadout,
        physicalMagneticBarrierShortJunctionReadout] at barrier

/-- Positive bath weight is not a substitute for positive temperature. -/
noncomputable def zeroTemperatureNoiseReadout :
    ThermalSwitchingNoiseFormulaReadout :=
  { physicalThermalQuasiparticleNoiseReadout with temperatureValue := 0 }

theorem positive_bath_weight_does_not_make_zero_temperature_switching_valid :
    0 < zeroTemperatureNoiseReadout.symmetricBathWeightValue /\
      ¬zeroTemperatureNoiseReadout.SourceFormulaAt := by
  constructor
  · norm_num [zeroTemperatureNoiseReadout,
      physicalThermalQuasiparticleNoiseReadout]
  · intro source
    have positive := source.1.2.1
    norm_num [zeroTemperatureNoiseReadout] at positive

/-- The simplified switching formula requires the source's bath symmetry. -/
noncomputable def unsymmetricBathMistakenForSymmetricNoise :
    ThermalSwitchingNoiseFormulaReadout :=
  { physicalThermalQuasiparticleNoiseReadout with secondBathWeightValue := 2 }

theorem unequal_bath_weights_do_not_supply_the_symmetric_source_formula :
    unsymmetricBathMistakenForSymmetricNoise.firstBathWeightValue ≠
        unsymmetricBathMistakenForSymmetricNoise.secondBathWeightValue /\
      ¬unsymmetricBathMistakenForSymmetricNoise.SourceFormulaAt := by
  constructor
  · norm_num [unsymmetricBathMistakenForSymmetricNoise,
      physicalThermalQuasiparticleNoiseReadout]
  · intro source
    have symmetric := source.2.1.2
    norm_num [unsymmetricBathMistakenForSymmetricNoise,
      physicalThermalQuasiparticleNoiseReadout] at symmetric

/-- The protected fixed-parity branch is not the long-time thermal current. -/
noncomputable def fixedBranchMistakenForThermalEquilibrium :
    ThermalSwitchingNoiseFormulaReadout :=
  { physicalThermalQuasiparticleNoiseReadout with
    equilibriumCurrentValueAt :=
      physicalTransparentShortJunctionReadout.positiveBranchCurrentValueAt }

theorem protected_branch_current_is_not_the_thermal_equilibrium_current :
    fixedBranchMistakenForThermalEquilibrium.equilibriumCurrentValueAt Real.pi = 1 /\
      ¬fixedBranchMistakenForThermalEquilibrium.SourceFormulaAt := by
  constructor
  · norm_num [fixedBranchMistakenForThermalEquilibrium,
      physicalTransparentShortJunctionReadout, Real.sin_pi_div_two]
  · intro source
    have equilibrium := source.2.2.2.2.1 Real.pi
    norm_num [fixedBranchMistakenForThermalEquilibrium,
      physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout,
      Real.sin_pi_div_two, Real.cos_pi_div_two] at equilibrium

/-- Matching `S(0)` does not establish the original frequency dependence. -/
noncomputable def flatSpectrumMistakenForLorentzianNoise :
    ThermalSwitchingNoiseFormulaReadout :=
  { physicalThermalQuasiparticleNoiseReadout with
    noiseSpectrumValueAt := fun _ => 1 }

theorem correct_zero_frequency_readout_does_not_allow_flat_noise_spectrum :
    flatSpectrumMistakenForLorentzianNoise.ZeroFrequencyReadoutAt /\
      ¬flatSpectrumMistakenForLorentzianNoise.SourceFormulaAt := by
  constructor
  · rfl
  · intro source
    have lorentzian := source.2.2.2.2.2.2.2.1 4
    dsimp [flatSpectrumMistakenForLorentzianNoise,
      physicalThermalQuasiparticleNoiseReadout,
      physicalTransparentShortJunctionReadout,
      ThermalSwitchingNoiseFormulaReadout.selectedHalfThermalEnergy]
      at lorentzian
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at lorentzian
    simp [Real.cosh_zero] at lorentzian
    norm_num at lorentzian

/-- The full frequency spectrum alone does not justify an unrelated `S(0)`. -/
noncomputable def wrongZeroFrequencyNoiseReadout :
    ThermalSwitchingNoiseFormulaReadout :=
  { physicalThermalQuasiparticleNoiseReadout with zeroFrequencyNoiseValue := 2 }

theorem lorentzian_spectrum_does_not_allow_wrong_zero_frequency_readout :
    wrongZeroFrequencyNoiseReadout.EquationTwelveNoiseSpectrumAt /\
      ¬wrongZeroFrequencyNoiseReadout.SourceFormulaAt := by
  constructor
  · exact thermal_quasiparticle_source_realizes_original_rates_and_noise
      |>.1.2.2.2.2.2.2.2.1
  · intro source
    have readout := source.2.2.2.2.2.2.2.2
    simp [ThermalSwitchingNoiseFormulaReadout.ZeroFrequencyReadoutAt,
      wrongZeroFrequencyNoiseReadout,
      physicalThermalQuasiparticleNoiseReadout] at readout

/-- A positive bath with weight equal to its prefactor is not thermally activated. -/
noncomputable def unsuppressedQuasiparticleBathReadout :
    ThermalSwitchingNoiseFormulaReadout :=
  { physicalThermalQuasiparticleNoiseReadout with bathActivationPrefactorValue := 1 }

theorem unsuppressed_bath_does_not_satisfy_quasiparticle_activation :
    unsuppressedQuasiparticleBathReadout.FormulaDomainAt /\
      ¬unsuppressedQuasiparticleBathReadout.SourceFormulaAt := by
  constructor
  · norm_num [ThermalSwitchingNoiseFormulaReadout.FormulaDomainAt,
      unsuppressedQuasiparticleBathReadout,
      physicalThermalQuasiparticleNoiseReadout]
  · intro source
    have suppressed := unsuppressedQuasiparticleBathReadout
      |>.thermal_quasiparticle_activation_is_strictly_suppressed
        source.1 rfl source.2.2.1
    norm_num [unsuppressedQuasiparticleBathReadout,
      physicalThermalQuasiparticleNoiseReadout] at suppressed

end SourceFormulaCountermodels

/--
Paper-local physical vocabulary. It stores selected physical data and
proposition-valued relations, never proofs of calculations or conclusions.
-/
structure QSHIJunctionFramework (T : FuKaneTypes) where
  qshiDescription : T.Description
  junctionDescription : T.Description
  qshiSystem : T.System
  selectedJunction : T.Junction
  bdgHamiltonian : T.Hamiltonian
  lowEnergyHamiltonian : T.Hamiltonian
  superconductingGapHamiltonian : T.Hamiltonian
  magneticGapHamiltonian : T.Hamiltonian
  interfaceLowEnergyHamiltonian : T.Hamiltonian
  superconductingMagneticInterface : T.Interface
  interfaceMajoranaMode : T.Mode
  chemicalPotentialScale : T.EnergyScale
  pairingGapScale : T.EnergyScale
  magneticGapScale : T.EnergyScale
  combinedBulkGapScale : T.EnergyScale
  majoranaInterfaceGapFormulaReadout : MajoranaInterfaceGapFormulaReadout
  shortJunctionFormulaReadout : ShortJunctionJosephsonFormulaReadout
  thermalSwitchingNoiseFormulaReadout : ThermalSwitchingNoiseFormulaReadout
  energyScaleValueAt : T.EnergyScale → Real
  junctionPhaseValueAt : T.Advance → Real
  transmissionProbabilityValueAt : T.Junction → Real
  junctionLengthValueAt : T.Junction → Real
  andreevEnergyValueAt : T.Spectrum → Real → Real
  branchHamiltonianValueAt : T.State → Real → Real
  branchCurrentValueAt : T.Current → Real → Real
  thermalTemperatureValueAt : T.Regime → Real
  bathWeightValueAt : T.Rate → Real
  upwardSwitchingRateValueAt : T.Rate → Real
  downwardSwitchingRateValueAt : T.Rate → Real
  equilibriumCurrentValueAt : T.Junction → Real → Real
  noiseSpectrumValueAt : T.Noise → Real → Real
  zeroFrequencyNoiseValueAt : T.Noise → Real
  andreevSpectrum : T.Spectrum
  emptyAndreevState : T.State
  occupiedAndreevState : T.State
  evenSector : T.Sector
  oddSector : T.Sector
  twoPiAdvance : T.Advance
  fourPiAdvance : T.Advance
  positiveBranchCurrent : T.Current
  negativeBranchCurrent : T.Current
  telegraphNoise : T.Noise
  switchingRate : T.Rate
  hgCdTeCandidate : T.Material
  junctionRegime : T.Regime
  majoranaInterfaceRegime : T.Regime
  shortLowTemperatureRegime : T.Regime
  finiteTemperatureRegime : T.Regime

  descriptionValidAt : T.Description → T.Regime → Prop
  qshiBulkInsulatingAt : T.System → T.Regime → Prop
  qshiHasSingleHelicalEdgePairAt : T.System → T.Regime → Prop
  timeReversalSuppressesElasticBackscatteringAt :
    T.System → T.Regime → Prop
  proximityPairingInducedAt : T.System → T.Regime → Prop
  superconductingQSHIJunctionAt :
    T.Junction → T.System → T.Regime → Prop
  hamiltonianGovernsJunctionAt :
    T.Hamiltonian → T.Junction → T.Regime → Prop
  bdgHamiltonianSpecifiedAt : T.Hamiltonian → T.Regime → Prop
  bdgParticleHoleRelationAt : T.Hamiltonian → T.Regime → Prop

  descriptionModelsSystemAt :
    T.Description → T.System → T.Regime → Prop
  hamiltonianGovernsSystemAt :
    T.Hamiltonian → T.System → T.Regime → Prop
  chemicalPotentialSpecifiedAt :
    T.EnergyScale → T.Description → T.Regime → Prop
  pairingGapSpecifiedAt :
    T.EnergyScale → T.Hamiltonian → T.Regime → Prop
  zeemanMassSpecifiedAt :
    T.EnergyScale → T.Hamiltonian → T.Regime → Prop
  magneticScaleExceedsChemicalPotentialAt :
    T.EnergyScale → T.EnergyScale → T.Regime → Prop
  zeemanMassOpensInsulatingGapAt :
    T.Hamiltonian → T.System → T.Regime → Prop
  superconductingGapDominatedAt : T.Hamiltonian → T.Regime → Prop
  magneticGapDominatedAt : T.Hamiltonian → T.Regime → Prop
  interfaceSeparatesGapDominatedPhasesAt :
    T.Interface → InterfacePhase → InterfacePhase → T.Regime → Prop
  gapDominanceSelectsPhaseAt :
    T.Description → T.Hamiltonian → InterfacePhase → T.Regime → Prop
  bulkSpectrumGappedAt : T.Hamiltonian → T.Regime → Prop
  combinedGapMinimumFormulaCalculatedAt :
    T.EnergyScale → T.EnergyScale → T.EnergyScale →
      T.Description → T.Regime → Prop
  singleBandGapClosingConditionCalculatedAt :
    T.EnergyScale → T.EnergyScale → T.Description → T.Regime → Prop
  nearEqualMassScalesAt :
    T.EnergyScale → T.EnergyScale → T.Interface → T.Regime → Prop
  lowEnergySSHInterfaceReductionAt :
    T.Description → T.Hamiltonian → T.EnergyScale → T.EnergyScale →
      T.Interface → T.Regime → Prop
  pairingMinusMagneticMassChangesSignAt :
    T.EnergyScale → T.EnergyScale → T.Interface → T.Regime → Prop
  knownSSHSignChangingMassZeroModeAt :
    T.Mode → T.Hamiltonian → T.Interface → T.Regime → Prop
  modeSolvesInterfaceEquationAt :
    T.Mode → T.Interface → T.Description → T.Regime → Prop
  modeLocalizedAt : T.Mode → T.Interface → T.Regime → Prop
  modeAtZeroEnergyForAt : T.Mode → T.Description → T.Regime → Prop
  modeSelfConjugate : T.Mode → Prop

  andreevSpectrumCalculatedAt :
    T.Spectrum → T.Hamiltonian → T.Junction → T.Regime → Prop
  singleParticleHoleRelatedBoundStatePairAt :
    T.Spectrum → T.Junction → T.Regime → Prop
  shortJunctionHalfPhaseEnergyCalculatedAt :
    T.Spectrum → T.Advance → T.Junction → T.Regime → Prop
  lowEnergyHamiltonianCalculatedAt :
    T.Hamiltonian → T.Spectrum → T.Junction → T.Regime → Prop
  stateOccupiesAndreevLevelAt :
    T.State → T.Sector → T.Hamiltonian → T.Regime → Prop
  sectorsHaveOppositeFermionParity :
    T.Sector → T.Sector → Prop
  zeroEnergyCrossingCalculatedAt :
    T.Spectrum → T.Junction → T.Regime → Prop

  localFermionParityConservedAt : T.Junction → T.Regime → Prop
  mixingSelectedStatesRequiresParityChangeAt :
    T.State → T.State → T.Junction → T.Regime → Prop
  localParityForbidsSelectedStateMixingAt :
    T.State → T.State → T.Junction → T.Regime → Prop
  zeroEnergyCrossingProtectedAt :
    T.Spectrum → T.Junction → T.Regime → Prop
  localHamiltonianReturnsAfterAt :
    T.Hamiltonian → T.Advance → T.Regime → Prop
  phaseAdvanceTraversesSingleCrossingAt :
    T.Advance → T.Spectrum → T.Regime → Prop
  phaseAdvanceExchangesSectorsAt :
    T.Junction → T.Advance → T.Sector → T.Sector → T.Regime → Prop
  phaseAdvanceReturnsSectorAt :
    T.Junction → T.Advance → T.Sector → T.Regime → Prop
  majoranaSignTransformationCalculatedAt :
    T.Advance → T.Hamiltonian → T.Regime → Prop
  qshiFluxInsertionTransfersParityAt :
    T.System → T.Junction → T.Advance → T.Regime → Prop
  totalFermionParityConservedAt :
    T.System → T.Junction → T.Regime → Prop
  globalHamiltoniansPhysicallyDistinctAfterFluxAt :
    T.System → T.Advance → T.Regime → Prop
  localFermionParityAnomalyInterpretedAt :
    T.System → T.Junction → T.Regime → Prop

  nearDegeneracyAt : T.Junction → T.Regime → Prop
  temperatureBelowInducedGapAt : T.Junction → T.Regime → Prop
  shortJunctionSingleLevelRegimeAt : T.Junction → T.Regime → Prop
  oppositeBranchCurrentsCalculatedAt :
    T.Current → T.Current → T.Spectrum → T.Regime → Prop
  parityViolatingTransitionsAbsentAt : T.Junction → T.Regime → Prop
  twoPiAdvanceExchangesCurrentBranchesAt :
    T.Junction → T.Advance → T.Current → T.Current → T.Regime → Prop
  fixedParityCurrentNotTwoPiPeriodicAt :
    T.Junction → T.Advance → T.Regime → Prop
  fixedParityCurrentFourPiPeriodicAt :
    T.Junction → T.Advance → T.Regime → Prop
  fractionalJosephsonEffectAt : T.Junction → T.Regime → Prop

  finiteTemperatureInelasticParityViolationAt :
    T.Junction → T.Regime → Prop
  availableFermionRequiredForSwitchAt :
    T.Junction → T.Regime → Prop
  switchingRateCalculatedAt :
    T.Rate → T.Junction → T.Regime → Prop
  switchingRateExponentiallySuppressedAtLowTemperature :
    T.Rate → T.Regime → Prop
  longTimeCurrentThermalizesAt : T.Junction → T.Regime → Prop
  shortTimeCurrentHasTelegraphNoiseAt :
    T.Noise → T.Junction → T.Regime → Prop
  noiseSpectrumCalculatedAt :
    T.Noise → T.Rate → T.Junction → T.Regime → Prop
  lowFrequencyNoiseDivergesAsTemperatureFallsAt :
    T.Noise → T.Regime → Prop
  proposedNoiseProbeTargetsParityAnomalyAt :
    T.Noise → T.Junction → T.Regime → Prop
  candidateMaterialAt : T.Material → T.Regime → Prop
  experimentalObservationEstablishedAt :
    T.Material → T.Junction → Prop

  theoryUsesSelectedJunctionModelAt :
    FuKaneTheory →
      T.Junction → T.Sector → T.Sector → T.Advance → T.Advance →
        T.Regime → Prop
  selectedJunctionModelRepresentsWorldAt :
    T.Junction → T.Sector → T.Sector → T.Advance → T.Advance →
      T.Regime → FuKaneWorld → Prop
  theoryAcceptsSharedClaimAt :
    FuKaneTheory →
      T.Junction → T.Sector → T.Sector → T.Advance → T.Advance →
        T.Regime → ParityResolvedJosephsonClaim → Prop
  worldRealizesSharedClaimAt :
    FuKaneWorld →
      T.Junction → T.Sector → T.Sector → T.Advance → T.Advance →
        T.Regime → ParityResolvedJosephsonClaim → Prop

namespace QSHIJunctionFramework

variable {T : FuKaneTypes}

/--
The scalar source readout is tied to this framework's exact selected energy
scales before the bulk route may retain it.
-/
def SelectedMajoranaInterfaceGapSourceFormulaAt
    (framework : QSHIJunctionFramework T) : Prop :=
  let readout := framework.majoranaInterfaceGapFormulaReadout
  readout.chemicalPotentialValue =
      framework.energyScaleValueAt framework.chemicalPotentialScale ∧
    readout.pairingMagnitudeValue =
        framework.energyScaleValueAt framework.pairingGapScale ∧
      readout.magneticMassValue =
          framework.energyScaleValueAt framework.magneticGapScale ∧
        readout.combinedGapValue =
            framework.energyScaleValueAt framework.combinedBulkGapScale ∧
          readout.SourceFormulaAt

/-- Equations (4)-(5) refer to this junction, spectrum, and occupation states. -/
def SelectedShortJunctionSpectrumSourceFormulaAt
    (framework : QSHIJunctionFramework T) : Prop :=
  let readout := framework.shortJunctionFormulaReadout
  readout.SpectrumSourceAt /\
    readout.pairingMagnitudeValue =
        framework.energyScaleValueAt framework.pairingGapScale /\
      readout.transmissionProbabilityValue =
          framework.transmissionProbabilityValueAt framework.selectedJunction /\
        readout.junctionLengthValue =
            framework.junctionLengthValueAt framework.selectedJunction /\
          (∀ phase,
            readout.andreevEnergyValueAt phase =
              framework.andreevEnergyValueAt framework.andreevSpectrum phase) /\
            (∀ phase,
              readout.emptyBranchHamiltonianValueAt phase =
                framework.branchHamiltonianValueAt
                  framework.emptyAndreevState phase) /\
              ∀ phase,
                readout.occupiedBranchHamiltonianValueAt phase =
                  framework.branchHamiltonianValueAt
                    framework.occupiedAndreevState phase

/-- Equation (6) links the printed current to the exact selected branches. -/
def SelectedJosephsonCurrentSourceFormulaAt
    (framework : QSHIJunctionFramework T) : Prop :=
  let readout := framework.shortJunctionFormulaReadout
  readout.SourceFormulaAt /\
    framework.junctionPhaseValueAt framework.twoPiAdvance = 2 * Real.pi /\
      framework.junctionPhaseValueAt framework.fourPiAdvance = 4 * Real.pi /\
        (∀ phase,
          readout.positiveBranchCurrentValueAt phase =
            framework.branchCurrentValueAt framework.positiveBranchCurrent phase) /\
          ∀ phase,
            readout.negativeBranchCurrentValueAt phase =
              framework.branchCurrentValueAt framework.negativeBranchCurrent phase

/-- Equations (9)-(11) retain the selected temperature and both actual rates. -/
def SelectedThermalSwitchingRateSourceFormulaAt
    (framework : QSHIJunctionFramework T) : Prop :=
  let readout := framework.thermalSwitchingNoiseFormulaReadout
  readout.FormulaDomainAt /\
    readout.SymmetricBathWeightsAt /\
      readout.EquationElevenActivationAt /\
        readout.EquationNineSwitchingRatesAt /\
          readout.KineticRelaxationFormulaAt /\
            readout.pairingMagnitudeValue =
                framework.energyScaleValueAt framework.pairingGapScale /\
              readout.temperatureValue =
                  framework.thermalTemperatureValueAt
                    framework.finiteTemperatureRegime /\
                readout.symmetricBathWeightValue =
                    framework.bathWeightValueAt framework.switchingRate /\
                  readout.upwardSwitchingRateValue =
                      framework.upwardSwitchingRateValueAt
                        framework.switchingRate /\
                    readout.downwardSwitchingRateValue =
                      framework.downwardSwitchingRateValueAt
                        framework.switchingRate

/-- Equations (7)-(13) use the same Andreev level, current, bath, and noise. -/
def SelectedThermalSwitchingNoiseSourceFormulaAt
    (framework : QSHIJunctionFramework T) : Prop :=
  let readout := framework.thermalSwitchingNoiseFormulaReadout
  readout.SourceFormulaAt /\
    readout.MatchesShortJunctionAt framework.shortJunctionFormulaReadout /\
      framework.SelectedThermalSwitchingRateSourceFormulaAt /\
        (∀ phase,
          readout.equilibriumCurrentValueAt phase =
            framework.equilibriumCurrentValueAt
              framework.selectedJunction phase) /\
          (∀ frequency,
            readout.noiseSpectrumValueAt frequency =
              framework.noiseSpectrumValueAt framework.telegraphNoise frequency) /\
            readout.zeroFrequencyNoiseValue =
              framework.zeroFrequencyNoiseValueAt framework.telegraphNoise

theorem selected_gap_source_formula_recovers_printed_gap_and_closing
    (framework : QSHIJunctionFramework T)
    (formula : framework.SelectedMajoranaInterfaceGapSourceFormulaAt) :
    MajoranaInterfaceGapFormulaReadout.MagneticInsulatingConditionAt
        framework.majoranaInterfaceGapFormulaReadout ∧
      MajoranaInterfaceGapFormulaReadout.CombinedGapEquationAt
          framework.majoranaInterfaceGapFormulaReadout ∧
        MajoranaInterfaceGapFormulaReadout.SingleBandClosingEquationAt
          framework.majoranaInterfaceGapFormulaReadout := by
  rcases formula with ⟨_, _, _, _, source⟩
  exact
    MajoranaInterfaceGapFormulaReadout.source_formula_retains_magnetic_criterion_gap_and_closing
      framework.majoranaInterfaceGapFormulaReadout source

def MajoranaInterfaceSetup
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.descriptionValidAt
      framework.qshiDescription framework.majoranaInterfaceRegime ∧
    framework.descriptionModelsSystemAt
        framework.qshiDescription framework.qshiSystem
          framework.majoranaInterfaceRegime ∧
      framework.qshiBulkInsulatingAt
          framework.qshiSystem framework.majoranaInterfaceRegime ∧
          framework.qshiHasSingleHelicalEdgePairAt
              framework.qshiSystem framework.majoranaInterfaceRegime ∧
            framework.proximityPairingInducedAt
                framework.qshiSystem framework.majoranaInterfaceRegime ∧
              framework.bdgHamiltonianSpecifiedAt
                  framework.bdgHamiltonian
                    framework.majoranaInterfaceRegime ∧
                framework.hamiltonianGovernsSystemAt
                    framework.bdgHamiltonian framework.qshiSystem
                      framework.majoranaInterfaceRegime ∧
                  framework.bdgParticleHoleRelationAt
                      framework.bdgHamiltonian
                        framework.majoranaInterfaceRegime ∧
                    framework.chemicalPotentialSpecifiedAt
                        framework.chemicalPotentialScale
                          framework.qshiDescription
                            framework.majoranaInterfaceRegime ∧
                      framework.pairingGapSpecifiedAt
                          framework.pairingGapScale
                            framework.superconductingGapHamiltonian
                              framework.majoranaInterfaceRegime ∧
                        framework.zeemanMassSpecifiedAt
                            framework.magneticGapScale
                              framework.magneticGapHamiltonian
                                framework.majoranaInterfaceRegime ∧
                          framework.hamiltonianGovernsSystemAt
                              framework.superconductingGapHamiltonian
                                framework.qshiSystem
                                  framework.majoranaInterfaceRegime ∧
              framework.hamiltonianGovernsSystemAt
                  framework.magneticGapHamiltonian framework.qshiSystem
                    framework.majoranaInterfaceRegime ∧
                framework.interfaceSeparatesGapDominatedPhasesAt
                  framework.superconductingMagneticInterface
                    .superconductingDominated .magneticDominated
                      framework.majoranaInterfaceRegime

def MajoranaBulkPhaseCalculation
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.MajoranaInterfaceSetup →
    framework.magneticScaleExceedsChemicalPotentialAt
        framework.magneticGapScale framework.chemicalPotentialScale
          framework.majoranaInterfaceRegime ∧
      framework.zeemanMassOpensInsulatingGapAt
          framework.magneticGapHamiltonian framework.qshiSystem
            framework.majoranaInterfaceRegime ∧
        framework.superconductingGapDominatedAt
            framework.superconductingGapHamiltonian
              framework.majoranaInterfaceRegime ∧
          framework.magneticGapDominatedAt
              framework.magneticGapHamiltonian
                framework.majoranaInterfaceRegime ∧
            framework.combinedGapMinimumFormulaCalculatedAt
                framework.combinedBulkGapScale framework.pairingGapScale
                  framework.magneticGapScale framework.qshiDescription
                    framework.majoranaInterfaceRegime ∧
              framework.singleBandGapClosingConditionCalculatedAt
                  framework.pairingGapScale framework.magneticGapScale
                    framework.qshiDescription
                      framework.majoranaInterfaceRegime ∧
                framework.SelectedMajoranaInterfaceGapSourceFormulaAt ∧
                  framework.nearEqualMassScalesAt
                      framework.pairingGapScale framework.magneticGapScale
                        framework.superconductingMagneticInterface
                          framework.majoranaInterfaceRegime ∧
                  framework.gapDominanceSelectsPhaseAt
                      framework.qshiDescription
                        framework.superconductingGapHamiltonian
                          .superconductingDominated
                            framework.majoranaInterfaceRegime ∧
                    framework.gapDominanceSelectsPhaseAt
                        framework.qshiDescription
                          framework.magneticGapHamiltonian
                            .magneticDominated
                              framework.majoranaInterfaceRegime ∧
                      framework.bulkSpectrumGappedAt
                          framework.superconductingGapHamiltonian
                            framework.majoranaInterfaceRegime ∧
                        framework.bulkSpectrumGappedAt
                            framework.magneticGapHamiltonian
                              framework.majoranaInterfaceRegime ∧
                          framework.lowEnergySSHInterfaceReductionAt
                              framework.qshiDescription
                                framework.interfaceLowEnergyHamiltonian
                                  framework.pairingGapScale
                                    framework.magneticGapScale
                                      framework.superconductingMagneticInterface
                                        framework.majoranaInterfaceRegime ∧
                            framework.pairingMinusMagneticMassChangesSignAt
                                framework.pairingGapScale
                                  framework.magneticGapScale
                                    framework.superconductingMagneticInterface
                                      framework.majoranaInterfaceRegime

theorem majorana_bulk_phase_calculation_retains_source_formula
    (framework : QSHIJunctionFramework T)
    (setup : framework.MajoranaInterfaceSetup)
    (bulk : framework.MajoranaBulkPhaseCalculation) :
    framework.SelectedMajoranaInterfaceGapSourceFormulaAt := by
  rcases bulk setup with
    ⟨_magneticAboveChemical, _zeemanGap, _superconductingDominance,
      _magneticDominance, _gapFormula, _criticalClosing, sourceFormula,
      _nearCritical, _superconductingPhase, _magneticPhase,
      _superconductingGap, _magneticGap, _sshReduction, _signChange⟩
  exact sourceFormula

/--
The known SSH sign-changing-mass zero-mode result is imported explicitly.
Fu and Kane apply it to their reduced interface Hamiltonian and identify the
associated Bogoliubov operator as self-conjugate.
-/
def ImportedSSHZeroModeCalculation
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.MajoranaInterfaceSetup →
    framework.MajoranaBulkPhaseCalculation →
      framework.knownSSHSignChangingMassZeroModeAt
          framework.interfaceMajoranaMode
            framework.interfaceLowEnergyHamiltonian
              framework.superconductingMagneticInterface
                framework.majoranaInterfaceRegime ∧
        framework.modeSolvesInterfaceEquationAt
            framework.interfaceMajoranaMode
              framework.superconductingMagneticInterface
                framework.qshiDescription
                  framework.majoranaInterfaceRegime ∧
          framework.modeLocalizedAt
              framework.interfaceMajoranaMode
                framework.superconductingMagneticInterface
                  framework.majoranaInterfaceRegime ∧
            framework.modeAtZeroEnergyForAt
                framework.interfaceMajoranaMode framework.qshiDescription
                  framework.majoranaInterfaceRegime

/--
At zero energy a self-conjugate representative must be selected from the
particle-hole-invariant sector. A zero eigenvalue alone does not fix the
adjoint of an arbitrarily selected operator. This paper-local identification
is kept separate from the imported SSH bound-state result.
-/
def BdGZeroModeSelfConjugacyIdentification
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.MajoranaInterfaceSetup →
    framework.ImportedSSHZeroModeCalculation →
      framework.bdgParticleHoleRelationAt
          framework.bdgHamiltonian framework.majoranaInterfaceRegime →
        framework.modeAtZeroEnergyForAt
            framework.interfaceMajoranaMode framework.qshiDescription
              framework.majoranaInterfaceRegime →
          framework.modeSelfConjugate framework.interfaceMajoranaMode

def EstablishedMajoranaInterface
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.MajoranaInterfaceSetup ∧
    framework.magneticScaleExceedsChemicalPotentialAt
        framework.magneticGapScale framework.chemicalPotentialScale
          framework.majoranaInterfaceRegime ∧
      framework.zeemanMassOpensInsulatingGapAt
          framework.magneticGapHamiltonian framework.qshiSystem
            framework.majoranaInterfaceRegime ∧
        framework.superconductingGapDominatedAt
            framework.superconductingGapHamiltonian
              framework.majoranaInterfaceRegime ∧
          framework.magneticGapDominatedAt
              framework.magneticGapHamiltonian
                framework.majoranaInterfaceRegime ∧
            framework.combinedGapMinimumFormulaCalculatedAt
                framework.combinedBulkGapScale framework.pairingGapScale
                  framework.magneticGapScale framework.qshiDescription
                    framework.majoranaInterfaceRegime ∧
              framework.singleBandGapClosingConditionCalculatedAt
                  framework.pairingGapScale framework.magneticGapScale
                    framework.qshiDescription
                      framework.majoranaInterfaceRegime ∧
                framework.SelectedMajoranaInterfaceGapSourceFormulaAt ∧
                  framework.nearEqualMassScalesAt
                      framework.pairingGapScale framework.magneticGapScale
                        framework.superconductingMagneticInterface
                          framework.majoranaInterfaceRegime ∧
                  framework.gapDominanceSelectsPhaseAt
                      framework.qshiDescription
                        framework.superconductingGapHamiltonian
                          .superconductingDominated
                            framework.majoranaInterfaceRegime ∧
                    framework.gapDominanceSelectsPhaseAt
                        framework.qshiDescription
                          framework.magneticGapHamiltonian
                            .magneticDominated
                              framework.majoranaInterfaceRegime ∧
                      framework.bulkSpectrumGappedAt
                          framework.superconductingGapHamiltonian
                            framework.majoranaInterfaceRegime ∧
                        framework.bulkSpectrumGappedAt
                            framework.magneticGapHamiltonian
                              framework.majoranaInterfaceRegime ∧
                          framework.lowEnergySSHInterfaceReductionAt
                              framework.qshiDescription
                                framework.interfaceLowEnergyHamiltonian
                                  framework.pairingGapScale
                                    framework.magneticGapScale
                                      framework.superconductingMagneticInterface
                                        framework.majoranaInterfaceRegime ∧
                            framework.pairingMinusMagneticMassChangesSignAt
                                framework.pairingGapScale
                                  framework.magneticGapScale
                                    framework.superconductingMagneticInterface
                                      framework.majoranaInterfaceRegime ∧
                              framework.knownSSHSignChangingMassZeroModeAt
                                  framework.interfaceMajoranaMode
                                    framework.interfaceLowEnergyHamiltonian
                                      framework.superconductingMagneticInterface
                                        framework.majoranaInterfaceRegime ∧
                                framework.modeSolvesInterfaceEquationAt
                                    framework.interfaceMajoranaMode
                                      framework.superconductingMagneticInterface
                                        framework.qshiDescription
                                          framework.majoranaInterfaceRegime ∧
                                  framework.modeLocalizedAt
                                      framework.interfaceMajoranaMode
                                        framework.superconductingMagneticInterface
                                          framework.majoranaInterfaceRegime ∧
                                    framework.modeAtZeroEnergyForAt
                                        framework.interfaceMajoranaMode
                                          framework.qshiDescription
                                            framework.majoranaInterfaceRegime ∧
                                      framework.modeSelfConjugate
                                        framework.interfaceMajoranaMode

theorem superconducting_magnetic_interface_has_majorana_zero_mode
    (framework : QSHIJunctionFramework T)
    (setup : framework.MajoranaInterfaceSetup)
    (bulk : framework.MajoranaBulkPhaseCalculation)
    (sourceFormula : framework.SelectedMajoranaInterfaceGapSourceFormulaAt)
    (zeroMode : framework.ImportedSSHZeroModeCalculation)
    (selfConjugacy : framework.BdGZeroModeSelfConjugacyIdentification) :
    framework.EstablishedMajoranaInterface := by
  have paperSetup := setup
  rcases setup with
    ⟨_valid, _models, _bulkInsulator, _helicalEdge, _proximity,
      _bdgSpecified, _bdgGoverns, particleHole, _chemicalPotential,
      _pairingGap, _magneticMass, _superconductingGoverns,
      _magneticGoverns, _separates⟩
  rcases bulk paperSetup with
    ⟨magneticAboveChemical, zeemanGap, superconductingDominance,
      magneticDominance, gapFormula, criticalClosing,
      _calculatedSourceFormula, nearCritical, superconductingPhase,
      magneticPhase, superconductingGap, magneticGap, sshReduction,
      signChange⟩
  rcases zeroMode paperSetup bulk with
    ⟨knownZeroMode, equation, localized, zeroEnergy⟩
  have selfConjugate :=
    selfConjugacy paperSetup zeroMode particleHole zeroEnergy
  exact
    ⟨paperSetup, magneticAboveChemical, zeemanGap,
      superconductingDominance, magneticDominance, gapFormula,
      criticalClosing, sourceFormula, nearCritical, superconductingPhase,
      magneticPhase, superconductingGap, magneticGap, sshReduction,
      signChange, knownZeroMode, equation, localized, zeroEnergy,
      selfConjugate⟩

theorem established_majorana_interface_retains_source_formula
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.SelectedMajoranaInterfaceGapSourceFormulaAt :=
  result.2.2.2.2.2.2.2.1

def JunctionSetup (framework : QSHIJunctionFramework T) : Prop :=
  framework.descriptionValidAt
      framework.qshiDescription framework.junctionRegime ∧
    framework.descriptionValidAt
        framework.junctionDescription framework.junctionRegime ∧
      framework.qshiBulkInsulatingAt
          framework.qshiSystem framework.junctionRegime ∧
        framework.qshiHasSingleHelicalEdgePairAt
            framework.qshiSystem framework.junctionRegime ∧
          framework.timeReversalSuppressesElasticBackscatteringAt
              framework.qshiSystem framework.junctionRegime ∧
            framework.proximityPairingInducedAt
                framework.qshiSystem framework.junctionRegime ∧
              framework.superconductingQSHIJunctionAt
                  framework.selectedJunction framework.qshiSystem
                    framework.junctionRegime ∧
                framework.hamiltonianGovernsJunctionAt
                    framework.bdgHamiltonian framework.selectedJunction
                      framework.junctionRegime ∧
                  framework.bdgHamiltonianSpecifiedAt
                    framework.bdgHamiltonian framework.junctionRegime

def AndreevSpectrumCalculation
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.JunctionSetup →
    framework.andreevSpectrumCalculatedAt
        framework.andreevSpectrum framework.bdgHamiltonian
          framework.selectedJunction framework.junctionRegime ∧
      framework.singleParticleHoleRelatedBoundStatePairAt
          framework.andreevSpectrum framework.selectedJunction
            framework.shortLowTemperatureRegime ∧
        framework.shortJunctionHalfPhaseEnergyCalculatedAt
            framework.andreevSpectrum framework.twoPiAdvance
              framework.selectedJunction
                framework.shortLowTemperatureRegime ∧
          framework.lowEnergyHamiltonianCalculatedAt
              framework.lowEnergyHamiltonian framework.andreevSpectrum
                framework.selectedJunction
                  framework.shortLowTemperatureRegime ∧
            framework.stateOccupiesAndreevLevelAt
                framework.emptyAndreevState framework.evenSector
                  framework.lowEnergyHamiltonian
                    framework.shortLowTemperatureRegime ∧
              framework.stateOccupiesAndreevLevelAt
                  framework.occupiedAndreevState framework.oddSector
                    framework.lowEnergyHamiltonian
                      framework.shortLowTemperatureRegime ∧
                framework.sectorsHaveOppositeFermionParity
                    framework.evenSector framework.oddSector ∧
                  framework.zeroEnergyCrossingCalculatedAt
                    framework.andreevSpectrum framework.selectedJunction
                      framework.shortLowTemperatureRegime ∧
                    framework.SelectedShortJunctionSpectrumSourceFormulaAt

def EstablishedJunctionSpectrum
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.JunctionSetup ∧
    framework.andreevSpectrumCalculatedAt
        framework.andreevSpectrum framework.bdgHamiltonian
          framework.selectedJunction framework.junctionRegime ∧
      framework.singleParticleHoleRelatedBoundStatePairAt
          framework.andreevSpectrum framework.selectedJunction
            framework.shortLowTemperatureRegime ∧
        framework.shortJunctionHalfPhaseEnergyCalculatedAt
            framework.andreevSpectrum framework.twoPiAdvance
              framework.selectedJunction
                framework.shortLowTemperatureRegime ∧
          framework.lowEnergyHamiltonianCalculatedAt
              framework.lowEnergyHamiltonian framework.andreevSpectrum
                framework.selectedJunction
                  framework.shortLowTemperatureRegime ∧
            framework.stateOccupiesAndreevLevelAt
                framework.emptyAndreevState framework.evenSector
                  framework.lowEnergyHamiltonian
                    framework.shortLowTemperatureRegime ∧
              framework.stateOccupiesAndreevLevelAt
                  framework.occupiedAndreevState framework.oddSector
                    framework.lowEnergyHamiltonian
                      framework.shortLowTemperatureRegime ∧
                framework.sectorsHaveOppositeFermionParity
                    framework.evenSector framework.oddSector ∧
                  framework.zeroEnergyCrossingCalculatedAt
                    framework.andreevSpectrum framework.selectedJunction
                      framework.shortLowTemperatureRegime ∧
                    framework.SelectedShortJunctionSpectrumSourceFormulaAt

theorem qshi_edge_and_proximity_define_the_parity_resolved_junction_spectrum
    (framework : QSHIJunctionFramework T)
    (setup : framework.JunctionSetup)
    (calculation : framework.AndreevSpectrumCalculation) :
    framework.EstablishedJunctionSpectrum :=
  ⟨setup, calculation setup⟩

theorem established_junction_spectrum_retains_printed_andreev_formulas
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedJunctionSpectrum) :
    framework.SelectedShortJunctionSpectrumSourceFormulaAt :=
  result.2.2.2.2.2.2.2.2.2

theorem established_junction_spectrum_derives_actual_zero_energy_crossing
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedJunctionSpectrum) :
    framework.andreevEnergyValueAt framework.andreevSpectrum Real.pi = 0 := by
  have selected :=
    framework.established_junction_spectrum_retains_printed_andreev_formulas result
  have crossing := framework.shortJunctionFormulaReadout
    |>.original_andreev_level_crosses_zero_at_pi selected.1.2.2.1
  rw [← selected.2.2.2.2.1 Real.pi]
  exact crossing

def ParityAnomalyCalculation
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.EstablishedJunctionSpectrum →
    framework.localFermionParityConservedAt
        framework.selectedJunction framework.shortLowTemperatureRegime ∧
      framework.mixingSelectedStatesRequiresParityChangeAt
          framework.emptyAndreevState framework.occupiedAndreevState
            framework.selectedJunction
              framework.shortLowTemperatureRegime ∧
        framework.localParityForbidsSelectedStateMixingAt
            framework.emptyAndreevState framework.occupiedAndreevState
              framework.selectedJunction
                framework.shortLowTemperatureRegime ∧
          framework.zeroEnergyCrossingProtectedAt
              framework.andreevSpectrum framework.selectedJunction
                framework.shortLowTemperatureRegime ∧
            framework.localHamiltonianReturnsAfterAt
                framework.bdgHamiltonian framework.twoPiAdvance
                  framework.shortLowTemperatureRegime ∧
              framework.phaseAdvanceTraversesSingleCrossingAt
                  framework.twoPiAdvance framework.andreevSpectrum
                    framework.shortLowTemperatureRegime ∧
                framework.phaseAdvanceExchangesSectorsAt
                    framework.selectedJunction framework.twoPiAdvance
                      framework.evenSector framework.oddSector
                        framework.shortLowTemperatureRegime ∧
                  framework.phaseAdvanceReturnsSectorAt
                      framework.selectedJunction framework.fourPiAdvance
                        framework.evenSector
                          framework.shortLowTemperatureRegime ∧
                    framework.phaseAdvanceReturnsSectorAt
                        framework.selectedJunction framework.fourPiAdvance
                          framework.oddSector
                            framework.shortLowTemperatureRegime ∧
                      framework.majoranaSignTransformationCalculatedAt
                          framework.twoPiAdvance framework.lowEnergyHamiltonian
                            framework.shortLowTemperatureRegime ∧
                        framework.qshiFluxInsertionTransfersParityAt
                            framework.qshiSystem framework.selectedJunction
                              framework.twoPiAdvance
                                framework.shortLowTemperatureRegime ∧
                          framework.totalFermionParityConservedAt
                              framework.qshiSystem framework.selectedJunction
                                framework.shortLowTemperatureRegime ∧
                            framework.globalHamiltoniansPhysicallyDistinctAfterFluxAt
                                framework.qshiSystem framework.twoPiAdvance
                                  framework.shortLowTemperatureRegime ∧
                              framework.localFermionParityAnomalyInterpretedAt
                                framework.qshiSystem framework.selectedJunction
                                  framework.shortLowTemperatureRegime

def EstablishedParityAnomaly
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.EstablishedJunctionSpectrum ∧
    framework.localFermionParityConservedAt
        framework.selectedJunction framework.shortLowTemperatureRegime ∧
      framework.localParityForbidsSelectedStateMixingAt
          framework.emptyAndreevState framework.occupiedAndreevState
            framework.selectedJunction
              framework.shortLowTemperatureRegime ∧
        framework.zeroEnergyCrossingProtectedAt
            framework.andreevSpectrum framework.selectedJunction
              framework.shortLowTemperatureRegime ∧
          framework.localHamiltonianReturnsAfterAt
              framework.bdgHamiltonian framework.twoPiAdvance
                framework.shortLowTemperatureRegime ∧
            framework.phaseAdvanceExchangesSectorsAt
                framework.selectedJunction framework.twoPiAdvance
                  framework.evenSector framework.oddSector
                    framework.shortLowTemperatureRegime ∧
              framework.phaseAdvanceReturnsSectorAt
                  framework.selectedJunction framework.fourPiAdvance
                    framework.evenSector
                      framework.shortLowTemperatureRegime ∧
                framework.phaseAdvanceReturnsSectorAt
                    framework.selectedJunction framework.fourPiAdvance
                      framework.oddSector
                        framework.shortLowTemperatureRegime ∧
                  framework.qshiFluxInsertionTransfersParityAt
                      framework.qshiSystem framework.selectedJunction
                        framework.twoPiAdvance
                          framework.shortLowTemperatureRegime ∧
                    framework.totalFermionParityConservedAt
                        framework.qshiSystem framework.selectedJunction
                          framework.shortLowTemperatureRegime ∧
                      framework.globalHamiltoniansPhysicallyDistinctAfterFluxAt
                          framework.qshiSystem framework.twoPiAdvance
                            framework.shortLowTemperatureRegime ∧
                        framework.localFermionParityAnomalyInterpretedAt
                          framework.qshiSystem framework.selectedJunction
                            framework.shortLowTemperatureRegime

theorem local_parity_and_bulk_transfer_establish_the_parity_anomaly
    (framework : QSHIJunctionFramework T)
    (spectrum : framework.EstablishedJunctionSpectrum)
    (calculation : framework.ParityAnomalyCalculation) :
    framework.EstablishedParityAnomaly := by
  rcases calculation spectrum with
    ⟨parity, _requiresParityChange, forbidsMixing, crossingProtected,
      localReturn, _singleCrossing, exchange, firstReturn, secondReturn,
      _majoranaSigns, transfer, totalParity, globalDistinct, anomaly⟩
  exact
    ⟨spectrum, parity, forbidsMixing, crossingProtected, localReturn,
      exchange, firstReturn, secondReturn, transfer, totalParity,
      globalDistinct, anomaly⟩

def FractionalResponseSetup
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.EstablishedParityAnomaly ∧
    framework.nearDegeneracyAt
        framework.selectedJunction framework.shortLowTemperatureRegime ∧
      framework.temperatureBelowInducedGapAt
          framework.selectedJunction
            framework.shortLowTemperatureRegime ∧
        framework.shortJunctionSingleLevelRegimeAt
          framework.selectedJunction framework.shortLowTemperatureRegime

def JosephsonCurrentCalculation
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.FractionalResponseSetup →
    framework.oppositeBranchCurrentsCalculatedAt
        framework.positiveBranchCurrent framework.negativeBranchCurrent
          framework.andreevSpectrum framework.shortLowTemperatureRegime ∧
      framework.parityViolatingTransitionsAbsentAt
          framework.selectedJunction framework.shortLowTemperatureRegime ∧
        framework.twoPiAdvanceExchangesCurrentBranchesAt
            framework.selectedJunction framework.twoPiAdvance
              framework.positiveBranchCurrent framework.negativeBranchCurrent
                framework.shortLowTemperatureRegime ∧
          framework.fixedParityCurrentNotTwoPiPeriodicAt
              framework.selectedJunction framework.twoPiAdvance
                framework.shortLowTemperatureRegime ∧
            framework.fixedParityCurrentFourPiPeriodicAt
                framework.selectedJunction framework.fourPiAdvance
                  framework.shortLowTemperatureRegime ∧
              framework.fractionalJosephsonEffectAt
                framework.selectedJunction framework.shortLowTemperatureRegime ∧
                framework.SelectedJosephsonCurrentSourceFormulaAt

def EstablishedFractionalJosephsonResponse
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.FractionalResponseSetup ∧
    framework.oppositeBranchCurrentsCalculatedAt
        framework.positiveBranchCurrent framework.negativeBranchCurrent
          framework.andreevSpectrum framework.shortLowTemperatureRegime ∧
      framework.parityViolatingTransitionsAbsentAt
          framework.selectedJunction framework.shortLowTemperatureRegime ∧
        framework.twoPiAdvanceExchangesCurrentBranchesAt
            framework.selectedJunction framework.twoPiAdvance
              framework.positiveBranchCurrent framework.negativeBranchCurrent
                framework.shortLowTemperatureRegime ∧
          framework.fixedParityCurrentNotTwoPiPeriodicAt
              framework.selectedJunction framework.twoPiAdvance
                framework.shortLowTemperatureRegime ∧
            framework.fixedParityCurrentFourPiPeriodicAt
                framework.selectedJunction framework.fourPiAdvance
                  framework.shortLowTemperatureRegime ∧
              framework.fractionalJosephsonEffectAt
                framework.selectedJunction framework.shortLowTemperatureRegime ∧
                framework.SelectedJosephsonCurrentSourceFormulaAt

theorem retained_parity_branch_gives_fractional_josephson_response
    (framework : QSHIJunctionFramework T)
    (setup : framework.FractionalResponseSetup)
    (calculation : framework.JosephsonCurrentCalculation) :
    framework.EstablishedFractionalJosephsonResponse :=
  ⟨setup, calculation setup⟩

theorem established_fractional_response_retains_printed_josephson_current
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedFractionalJosephsonResponse) :
    framework.SelectedJosephsonCurrentSourceFormulaAt :=
  result.2.2.2.2.2.2.2

theorem established_fractional_response_derives_actual_four_pi_current
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedFractionalJosephsonResponse) :
    (∀ phase,
      framework.branchCurrentValueAt framework.positiveBranchCurrent
          (phase + 4 * Real.pi) =
        framework.branchCurrentValueAt framework.positiveBranchCurrent phase) /\
      framework.branchCurrentValueAt framework.positiveBranchCurrent
          (Real.pi + 2 * Real.pi) ≠
        framework.branchCurrentValueAt framework.positiveBranchCurrent Real.pi := by
  have selected := framework
    |>.established_fractional_response_retains_printed_josephson_current result
  constructor
  · intro phase
    rw [← selected.2.2.2.1 (phase + 4 * Real.pi),
      ← selected.2.2.2.1 phase]
    exact framework.shortJunctionFormulaReadout
      |>.fixed_parity_current_returns_after_four_pi selected.1.2 phase
  · rw [← selected.2.2.2.1 (Real.pi + 2 * Real.pi),
      ← selected.2.2.2.1 Real.pi]
    exact framework.shortJunctionFormulaReadout
      |>.fixed_parity_current_is_not_two_pi_periodic selected.1

def SwitchingNoiseSetup
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.EstablishedFractionalJosephsonResponse ∧
    framework.finiteTemperatureInelasticParityViolationAt
        framework.selectedJunction framework.finiteTemperatureRegime ∧
      framework.availableFermionRequiredForSwitchAt
        framework.selectedJunction framework.finiteTemperatureRegime

def SwitchingRateCalculation
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.SwitchingNoiseSetup →
    framework.switchingRateCalculatedAt
        framework.switchingRate framework.selectedJunction
          framework.finiteTemperatureRegime ∧
      framework.switchingRateExponentiallySuppressedAtLowTemperature
        framework.switchingRate framework.finiteTemperatureRegime ∧
        framework.SelectedThermalSwitchingRateSourceFormulaAt

def TelegraphNoiseCalculation
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.SwitchingNoiseSetup →
    framework.switchingRateCalculatedAt
        framework.switchingRate framework.selectedJunction
          framework.finiteTemperatureRegime →
      framework.longTimeCurrentThermalizesAt
          framework.selectedJunction framework.finiteTemperatureRegime ∧
        framework.shortTimeCurrentHasTelegraphNoiseAt
            framework.telegraphNoise framework.selectedJunction
              framework.finiteTemperatureRegime ∧
          framework.noiseSpectrumCalculatedAt
              framework.telegraphNoise framework.switchingRate
                framework.selectedJunction
                  framework.finiteTemperatureRegime ∧
            framework.lowFrequencyNoiseDivergesAsTemperatureFallsAt
                framework.telegraphNoise
                  framework.finiteTemperatureRegime ∧
              framework.proposedNoiseProbeTargetsParityAnomalyAt
                framework.telegraphNoise framework.selectedJunction
                  framework.finiteTemperatureRegime ∧
                framework.SelectedThermalSwitchingNoiseSourceFormulaAt

def EstablishedParitySwitchingNoise
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.SwitchingNoiseSetup ∧
    framework.switchingRateCalculatedAt
        framework.switchingRate framework.selectedJunction
          framework.finiteTemperatureRegime ∧
      framework.switchingRateExponentiallySuppressedAtLowTemperature
          framework.switchingRate framework.finiteTemperatureRegime ∧
        framework.longTimeCurrentThermalizesAt
            framework.selectedJunction framework.finiteTemperatureRegime ∧
          framework.shortTimeCurrentHasTelegraphNoiseAt
              framework.telegraphNoise framework.selectedJunction
                framework.finiteTemperatureRegime ∧
            framework.noiseSpectrumCalculatedAt
                framework.telegraphNoise framework.switchingRate
                  framework.selectedJunction
                    framework.finiteTemperatureRegime ∧
              framework.lowFrequencyNoiseDivergesAsTemperatureFallsAt
                  framework.telegraphNoise
                    framework.finiteTemperatureRegime ∧
                framework.proposedNoiseProbeTargetsParityAnomalyAt
                    framework.telegraphNoise framework.selectedJunction
                      framework.finiteTemperatureRegime ∧
                  framework.candidateMaterialAt
                      framework.hgCdTeCandidate
                        framework.finiteTemperatureRegime ∧
                    (¬framework.experimentalObservationEstablishedAt
                      framework.hgCdTeCandidate framework.selectedJunction) ∧
                      framework.SelectedThermalSwitchingRateSourceFormulaAt ∧
                        framework.SelectedThermalSwitchingNoiseSourceFormulaAt

def ExperimentalScope
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.candidateMaterialAt
      framework.hgCdTeCandidate framework.finiteTemperatureRegime ∧
    ¬framework.experimentalObservationEstablishedAt
      framework.hgCdTeCandidate framework.selectedJunction

theorem proposed_material_and_probe_retain_open_experimental_status
    (framework : QSHIJunctionFramework T)
    (candidate :
      framework.candidateMaterialAt
        framework.hgCdTeCandidate framework.finiteTemperatureRegime)
    (observationOpen :
      ¬framework.experimentalObservationEstablishedAt
        framework.hgCdTeCandidate framework.selectedJunction) :
    framework.ExperimentalScope :=
  ⟨candidate, observationOpen⟩

theorem parity_violating_processes_give_suppressed_switching_and_telegraph_noise
    (framework : QSHIJunctionFramework T)
    (setup : framework.SwitchingNoiseSetup)
    (rate : framework.SwitchingRateCalculation)
    (noise : framework.TelegraphNoiseCalculation)
    (candidate :
      framework.candidateMaterialAt
        framework.hgCdTeCandidate framework.finiteTemperatureRegime)
    (observationOpen :
      ¬framework.experimentalObservationEstablishedAt
        framework.hgCdTeCandidate framework.selectedJunction) :
    framework.EstablishedParitySwitchingNoise := by
  rcases rate setup with ⟨rateCalculated, suppressed, rateSource⟩
  rcases noise setup rateCalculated with
    ⟨thermalized, telegraph, spectrum, divergence, probe, noiseSource⟩
  exact
    ⟨setup, rateCalculated, suppressed, thermalized, telegraph,
      spectrum, divergence, probe, candidate, observationOpen,
      rateSource, noiseSource⟩

theorem established_switching_noise_retains_printed_rate_and_noise_formulas
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedParitySwitchingNoise) :
    framework.SelectedThermalSwitchingRateSourceFormulaAt /\
      framework.SelectedThermalSwitchingNoiseSourceFormulaAt :=
  result.2.2.2.2.2.2.2.2.2.2

theorem established_switching_noise_derives_original_zero_frequency_limit
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedParitySwitchingNoise) :
    framework.zeroFrequencyNoiseValueAt framework.telegraphNoise =
      framework.thermalSwitchingNoiseFormulaReadout.branchCurrentMagnitudeValueAt
          framework.thermalSwitchingNoiseFormulaReadout.selectedPhaseValue ^ 2 /
        (framework.bathWeightValueAt framework.switchingRate *
          Real.cosh
            framework.thermalSwitchingNoiseFormulaReadout.selectedHalfThermalEnergy ^
              4) := by
  have selected := framework
    |>.established_switching_noise_retains_printed_rate_and_noise_formulas result
  have zeroNoise := framework.thermalSwitchingNoiseFormulaReadout
    |>.equation_twelve_and_kinetic_relaxation_give_equation_thirteen
      selected.2.1
  rw [← selected.2.2.2.2.2.2]
  rw [← selected.1.2.2.2.2.2.2.2.1]
  exact zeroNoise

theorem established_switching_noise_distinguishes_thermal_and_parity_periods
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedParitySwitchingNoise) :
    (∀ phase,
      framework.equilibriumCurrentValueAt framework.selectedJunction
          (phase + 2 * Real.pi) =
        framework.equilibriumCurrentValueAt framework.selectedJunction phase) /\
      framework.branchCurrentValueAt framework.positiveBranchCurrent
          (Real.pi + 2 * Real.pi) ≠
        framework.branchCurrentValueAt framework.positiveBranchCurrent Real.pi := by
  have response := result.1.1
  have current := framework
    |>.established_fractional_response_retains_printed_josephson_current response
  have noise := framework
    |>.established_switching_noise_retains_printed_rate_and_noise_formulas result
  constructor
  · intro phase
    rw [← noise.2.2.2.2.1 (phase + 2 * Real.pi),
      ← noise.2.2.2.2.1 phase]
    exact framework.thermalSwitchingNoiseFormulaReadout
      |>.thermal_equilibrium_current_is_two_pi_periodic
        framework.shortJunctionFormulaReadout current.1
        noise.2.1.2.2.2.2.1 noise.2.2.1 phase
  · exact framework
      |>.established_fractional_response_derives_actual_four_pi_current
        response |>.2

def CompleteScopedResult
    (framework : QSHIJunctionFramework T) : Prop :=
  framework.EstablishedMajoranaInterface ∧
    framework.EstablishedJunctionSpectrum ∧
      framework.EstablishedParityAnomaly ∧
        framework.EstablishedFractionalJosephsonResponse ∧
          framework.EstablishedParitySwitchingNoise

theorem complete_result_retains_original_spectrum_current_and_noise_formulas
    (framework : QSHIJunctionFramework T)
    (result : framework.CompleteScopedResult) :
    framework.SelectedShortJunctionSpectrumSourceFormulaAt /\
      framework.SelectedJosephsonCurrentSourceFormulaAt /\
        framework.SelectedThermalSwitchingRateSourceFormulaAt /\
          framework.SelectedThermalSwitchingNoiseSourceFormulaAt := by
  have spectrum := framework
    |>.established_junction_spectrum_retains_printed_andreev_formulas result.2.1
  have current := framework
    |>.established_fractional_response_retains_printed_josephson_current
      result.2.2.2.1
  have noise := framework
    |>.established_switching_noise_retains_printed_rate_and_noise_formulas
      result.2.2.2.2
  exact ⟨spectrum, current, noise.1, noise.2⟩

theorem independent_routes_establish_complete_scoped_result
    (framework : QSHIJunctionFramework T)
    (majoranaSetup : framework.MajoranaInterfaceSetup)
    (bulkCalculation : framework.MajoranaBulkPhaseCalculation)
    (zeroModeCalculation : framework.ImportedSSHZeroModeCalculation)
    (selfConjugacyIdentification :
      framework.BdGZeroModeSelfConjugacyIdentification)
    (junctionSetup : framework.JunctionSetup)
    (spectrumCalculation : framework.AndreevSpectrumCalculation)
    (parityCalculation : framework.ParityAnomalyCalculation)
    (fractionalSetup : framework.FractionalResponseSetup)
    (currentCalculation : framework.JosephsonCurrentCalculation)
    (noiseSetup : framework.SwitchingNoiseSetup)
    (rateCalculation : framework.SwitchingRateCalculation)
    (noiseCalculation : framework.TelegraphNoiseCalculation)
    (candidate :
      framework.candidateMaterialAt
        framework.hgCdTeCandidate framework.finiteTemperatureRegime)
    (observationOpen :
      ¬framework.experimentalObservationEstablishedAt
        framework.hgCdTeCandidate framework.selectedJunction) :
    framework.CompleteScopedResult := by
  have sourceFormula :=
    framework.majorana_bulk_phase_calculation_retains_source_formula
      majoranaSetup bulkCalculation
  have majorana :=
    framework.superconducting_magnetic_interface_has_majorana_zero_mode
      majoranaSetup bulkCalculation sourceFormula zeroModeCalculation
        selfConjugacyIdentification
  have spectrum :=
    framework
      |>.qshi_edge_and_proximity_define_the_parity_resolved_junction_spectrum
        junctionSetup spectrumCalculation
  have parity :=
    framework.local_parity_and_bulk_transfer_establish_the_parity_anomaly
      spectrum parityCalculation
  have fractional :=
    framework.retained_parity_branch_gives_fractional_josephson_response
      fractionalSetup currentCalculation
  have noise :=
    framework
      |>.parity_violating_processes_give_suppressed_switching_and_telegraph_noise
        noiseSetup rateCalculation noiseCalculation candidate observationOpen
  exact ⟨majorana, spectrum, parity, fractional, noise⟩

def toBoundaryMajoranaModeContext
    (framework : QSHIJunctionFramework T) :
    BoundaryMajoranaModeContext
      T.Description T.System T.Hamiltonian InterfacePhase
        T.Interface T.Mode T.Regime where
  selectedDescription := framework.qshiDescription
  selectedSystem := framework.qshiSystem
  selectedMajoranaHamiltonian := framework.superconductingGapHamiltonian
  selectedTrivialHamiltonian := framework.magneticGapHamiltonian
  selectedMajoranaPhase := .superconductingDominated
  selectedTrivialPhase := .magneticDominated
  selectedInterface := framework.superconductingMagneticInterface
  selectedMode := framework.interfaceMajoranaMode
  selectedRegime := framework.majoranaInterfaceRegime
  validity := { validAt := framework.descriptionValidAt }
  descriptionModelsSystem := framework.descriptionModelsSystemAt
  hamiltonianGovernsSystem := framework.hamiltonianGovernsSystemAt
  superconductingSystem := framework.proximityPairingInducedAt
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases :=
    framework.interfaceSeparatesGapDominatedPhasesAt
  phaseSelectedByBulkCriterion := framework.gapDominanceSelectsPhaseAt
  bulkSpectrumGapped := framework.bulkSpectrumGappedAt
  modeSolvesBoundaryEquation := framework.modeSolvesInterfaceEquationAt
  modeLocalizedAt := framework.modeLocalizedAt
  modeAtZeroEnergyFor := framework.modeAtZeroEnergyForAt
  modeSelfConjugate := framework.modeSelfConjugate

def boundaryMajoranaModel
    (framework : QSHIJunctionFramework T) :
    BoundaryMajoranaCalculationModel
      T.Description T.System T.Hamiltonian InterfacePhase
        T.Interface T.Mode T.Regime :=
  framework.toBoundaryMajoranaModeContext.modelAt
    framework.qshiDescription framework.qshiSystem
      framework.superconductingGapHamiltonian
        framework.magneticGapHamiltonian
          .superconductingDominated .magneticDominated
            framework.superconductingMagneticInterface
              framework.interfaceMajoranaMode
                framework.majoranaInterfaceRegime

theorem boundary_majorana_model_retains_paper_semantics
    (framework : QSHIJunctionFramework T) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSemanticsAt
        framework.boundaryMajoranaModel :=
  rfl

/-!
Author TeX lines 92-142: the source relation retains the superconducting and
magnetic mass setup, bulk gap-dominance calculation, selected scalar gap
formula, imported SSH sign-changing-mass zero mode, and the separate BdG
particle-hole self-conjugacy identification. It stores no established
interface result or shared boundary-Majorana endpoint.
-/
def fuKaneBoundaryMajoranaDerivationObtains
    (framework : QSHIJunctionFramework T) :
    FuKaneBoundaryMajoranaDerivation -> Prop
  | .superconductingMagneticMassInterfaceSSHZeroModeAndBdGSelfConjugacy =>
      framework.MajoranaInterfaceSetup ∧
        framework.MajoranaBulkPhaseCalculation ∧
          framework.SelectedMajoranaInterfaceGapSourceFormulaAt ∧
            framework.ImportedSSHZeroModeCalculation ∧
              framework.BdGZeroModeSelfConjugacyIdentification

def toBoundaryMajoranaInterpretation
    (framework : QSHIJunctionFramework T) :
    BoundaryMajoranaInterpretation
      (QSHIJunctionFramework T) T.System
        T.Description T.System T.Hamiltonian InterfacePhase
          T.Interface T.Mode T.Regime where
  theoryUsesBoundaryMajoranaModel := fun theory model =>
    theory = framework ∧ model = framework.boundaryMajoranaModel
  boundaryMajoranaModelRepresentsWorld := fun model world =>
    model = framework.boundaryMajoranaModel ∧ world = framework.qshiSystem
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toBoundaryMajoranaModeContext.SharedClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.qshiSystem ∧
      framework.toBoundaryMajoranaModeContext.SharedClaimHoldsAt model claim

theorem fu_kane_interface_setup_realizes_shared_majorana_setup
    (framework : QSHIJunctionFramework T)
    (setup : framework.MajoranaInterfaceSetup) :
    framework.toBoundaryMajoranaModeContext.BoundaryMajoranaSetupAt
      framework.qshiDescription framework.qshiSystem
        framework.superconductingGapHamiltonian
          framework.magneticGapHamiltonian
            .superconductingDominated .magneticDominated
              framework.superconductingMagneticInterface
                framework.majoranaInterfaceRegime := by
  rcases setup with
    ⟨valid, models, _bulkInsulator, _helicalEdge, proximity,
      _bdgSpecified, _bdgGoverns, _particleHole, _chemicalPotential,
      _pairingGap, _magneticMass, superconductingGoverns,
      magneticGoverns, separates⟩
  exact
    ⟨valid, models, superconductingGoverns, magneticGoverns,
      proximity,
      by
        show InterfacePhase.superconductingDominated ≠
          InterfacePhase.magneticDominated
        decide,
      by
        show InterfacePhase.superconductingDominated ≠
          InterfacePhase.magneticDominated
        decide,
      separates⟩

theorem fu_kane_interface_result_realizes_shared_majorana_setup
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext.BoundaryMajoranaSetupAt
      framework.qshiDescription framework.qshiSystem
        framework.superconductingGapHamiltonian
          framework.magneticGapHamiltonian
            .superconductingDominated .magneticDominated
              framework.superconductingMagneticInterface
                framework.majoranaInterfaceRegime :=
  framework.fu_kane_interface_setup_realizes_shared_majorana_setup result.1

theorem fu_kane_interface_setup_realizes_shared_selected_majorana_setup
    (framework : QSHIJunctionFramework T)
    (setup : framework.MajoranaInterfaceSetup) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSetupAt framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.selected_semantics_and_interface_setup_establish_selected_setup
      framework.boundary_majorana_model_retains_paper_semantics
      (framework.fu_kane_interface_setup_realizes_shared_majorana_setup setup)

theorem fu_kane_interface_result_realizes_shared_selected_majorana_setup
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSetupAt framework.boundaryMajoranaModel :=
  framework.fu_kane_interface_setup_realizes_shared_selected_majorana_setup
    result.1

theorem fu_kane_interface_result_realizes_shared_bulk_calculation
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext.BulkPhaseCalculationAt
      framework.qshiDescription framework.qshiSystem
        framework.superconductingGapHamiltonian
          framework.magneticGapHamiltonian
            .superconductingDominated .magneticDominated
              framework.superconductingMagneticInterface
                framework.majoranaInterfaceRegime := by
  intro _setup
  rcases result with
    ⟨_paperSetup, _magneticAboveChemical, _zeemanGap,
      _superconductingDominance, _magneticDominance, _gapFormula,
      _criticalClosing, _sourceFormula, _nearCritical, superconductingPhase,
      magneticPhase, superconductingGap, magneticGap, _sshReduction,
      _signChange, _knownZeroMode, _equation, _localized, _zeroEnergy,
      _selfConjugate⟩
  exact
    ⟨superconductingPhase, magneticPhase,
      superconductingGap, magneticGap⟩

theorem fu_kane_interface_result_realizes_shared_boundary_calculation
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext.BoundaryModeCalculationAt
      framework.qshiDescription framework.qshiSystem
        framework.superconductingGapHamiltonian
          framework.magneticGapHamiltonian
            .superconductingDominated .magneticDominated
              framework.superconductingMagneticInterface
                framework.interfaceMajoranaMode
                  framework.majoranaInterfaceRegime := by
  intro _setup _bulk
  rcases result with
    ⟨_paperSetup, _magneticAboveChemical, _zeemanGap,
      _superconductingDominance, _magneticDominance, _gapFormula,
      _criticalClosing, _sourceFormula, _nearCritical,
      _superconductingPhase,
      _magneticPhase, _superconductingGap, _magneticGap, _sshReduction,
      _signChange, _knownZeroMode, equation, localized, zeroEnergy,
      selfConjugate⟩
  exact ⟨equation, localized, zeroEnergy, selfConjugate⟩

theorem fu_kane_interface_inputs_make_shared_majorana_route_applicable
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext
      |>.BoundaryMajoranaRouteApplicableAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.setup_bulk_and_boundary_calculations_make_route_applicable
      framework.boundary_majorana_model_retains_paper_semantics
      (framework.fu_kane_interface_result_realizes_shared_majorana_setup
        result)
      (framework.fu_kane_interface_result_realizes_shared_bulk_calculation
        result)
      (framework
        |>.fu_kane_interface_result_realizes_shared_boundary_calculation
          result)

theorem fu_kane_interface_establishes_shared_boundary_majorana
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext
      |>.EstablishedBoundaryMajoranaModeAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.applicable_route_establishes_boundary_majorana_mode
      (framework
        |>.fu_kane_interface_inputs_make_shared_majorana_route_applicable
          result)

/--
Author TeX lines 92-142: the superconducting/magnetic interface, imported
SSH sign-changing-mass zero mode, and BdG self-conjugacy bridge exhibit one
direct shared boundary-Majorana model.
-/
theorem fu_kane_interface_exhibits_nonvacuous_shared_boundary_majorana
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.boundaryMajoranaModel
      |>.NonvacuousBoundaryMajoranaModeAt :=
  framework.toBoundaryMajoranaModeContext
    |>.established_boundary_majorana_exhibits_nonvacuous_mode
      (framework
        |>.fu_kane_interface_establishes_shared_boundary_majorana result)

/-- Fu-Kane's complete mass-interface route structurally explains its mode. -/
theorem fu_kane_interface_realizes_structural_boundary_majorana_explanation
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext
      |>.DirectStructuralBoundaryMajoranaExplanationAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.established_boundary_majorana_realizes_structural_explanation
      (framework
        |>.fu_kane_interface_establishes_shared_boundary_majorana result)

/-!
Fu and Kane's mass-interface, SSH-zero-mode, and BdG-self-conjugacy inputs
realize the source-sensitive explanation before a terminal interface result
or ordinary explanation is consumed.
-/
theorem
    mass_interface_inputs_realize_source_structural_boundary_majorana_explanation
    (framework : QSHIJunctionFramework T)
    (setup : framework.MajoranaInterfaceSetup)
    (bulk : framework.MajoranaBulkPhaseCalculation)
    (zeroMode : framework.ImportedSSHZeroModeCalculation)
    (selfConjugacy : framework.BdGZeroModeSelfConjugacyIdentification) :
    framework.toBoundaryMajoranaModeContext
      |>.DirectSourceStructuralBoundaryMajoranaExplanationAt
        framework.boundaryMajoranaModel
          .superconductingMagneticMassInterfaceSSHZeroModeAndBdGSelfConjugacy
            framework.fuKaneBoundaryMajoranaDerivationObtains := by
  have sourceFormula :=
    framework.majorana_bulk_phase_calculation_retains_source_formula
      setup bulk
  have result :=
    framework.superconducting_magnetic_interface_has_majorana_zero_mode
      setup bulk sourceFormula zeroMode selfConjugacy
  exact
    framework.toBoundaryMajoranaModeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_boundary_majorana_explanation
        .superconductingMagneticMassInterfaceSSHZeroModeAndBdGSelfConjugacy
          framework.fuKaneBoundaryMajoranaDerivationObtains
            ⟨setup, bulk, sourceFormula, zeroMode, selfConjugacy⟩
            (framework
              |>.fu_kane_interface_inputs_make_shared_majorana_route_applicable
                result)

theorem fu_kane_boundary_majorana_model_inputs_establish_grounding
    (framework : QSHIJunctionFramework T)
    (setup : framework.MajoranaInterfaceSetup) :
    framework.toBoundaryMajoranaModeContext
      |>.TheoryModelGroundingAt
        framework.toBoundaryMajoranaInterpretation
        framework framework.qshiSystem framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.theory_model_inputs_establish_grounding
      framework.toBoundaryMajoranaInterpretation
      (framework
        |>.fu_kane_interface_setup_realizes_shared_selected_majorana_setup
          setup)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)

theorem fu_kane_interface_establishes_grounded_shared_boundary_majorana
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedMajoranaInterface) :
    framework.toBoundaryMajoranaModeContext
      |>.TheoryModelGroundedBoundaryMajoranaModeAt
        framework.toBoundaryMajoranaInterpretation
        framework framework.qshiSystem framework.boundaryMajoranaModel := by
  have established :=
    framework.fu_kane_interface_establishes_shared_boundary_majorana result
  exact
    framework.toBoundaryMajoranaModeContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toBoundaryMajoranaInterpretation established
        (framework
          |>.fu_kane_boundary_majorana_model_inputs_establish_grounding
            result.1)

theorem grounded_fu_kane_interface_transfers_every_shared_majorana_claim
    (framework : QSHIJunctionFramework T)
    (grounded :
      framework.toBoundaryMajoranaModeContext
        |>.TheoryModelGroundedBoundaryMajoranaModeAt
          framework.toBoundaryMajoranaInterpretation
          framework framework.qshiSystem framework.boundaryMajoranaModel) :
    ∀ claim : BoundaryMajoranaClaim,
      (framework.toBoundaryMajoranaModeContext.toTheoryModelContext
        framework.toBoundaryMajoranaInterpretation
        |>.theoryEntails
          (BoundaryMajoranaModeContext.boundaryMajoranaTheoryAt
            framework framework.boundaryMajoranaModel)
          claim ()) ∧
        (framework.toBoundaryMajoranaModeContext.toTheoryModelContext
          framework.toBoundaryMajoranaInterpretation
          |>.trueIn
            (BoundaryMajoranaModeContext.boundaryMajoranaWorldAt
              framework.qshiSystem framework.boundaryMajoranaModel)
            claim ()) :=
  framework.toBoundaryMajoranaModeContext
    |>.grounded_boundary_majorana_transfers_all_claims_to_theory_and_world
      framework.toBoundaryMajoranaInterpretation grounded

def toParityResolvedFractionalJosephsonContext
    (framework : QSHIJunctionFramework T) :
    ParityResolvedFractionalJosephsonContext
      T.Junction T.Sector T.Advance T.Regime where
  selectedJunction := framework.selectedJunction
  selectedFirstSector := framework.evenSector
  selectedSecondSector := framework.oddSector
  selectedTwoPiAdvance := framework.twoPiAdvance
  selectedFourPiAdvance := framework.fourPiAdvance
  selectedRegime := framework.shortLowTemperatureRegime
  superconductingJunctionAt := fun junction regime =>
    junction = framework.selectedJunction ∧
      regime = framework.shortLowTemperatureRegime ∧
        framework.superconductingQSHIJunctionAt
          junction framework.qshiSystem framework.junctionRegime
  paritySectorOfAt := fun sector junction regime =>
    junction = framework.selectedJunction ∧
      regime = framework.shortLowTemperatureRegime ∧
        ((sector = framework.evenSector ∧
            framework.stateOccupiesAndreevLevelAt
              framework.emptyAndreevState sector
                framework.lowEnergyHamiltonian regime) ∨
          (sector = framework.oddSector ∧
            framework.stateOccupiesAndreevLevelAt
              framework.occupiedAndreevState sector
                framework.lowEnergyHamiltonian regime))
  sectorsPhysicallyDistinct :=
    framework.sectorsHaveOppositeFermionParity
  sectorsHaveOppositeFermionParity :=
    framework.sectorsHaveOppositeFermionParity
  branchRetentionConditionAt := fun junction regime =>
    framework.localFermionParityConservedAt junction regime ∧
      framework.parityViolatingTransitionsAbsentAt junction regime
  localJunctionDescriptionReturnsAfterAt := fun junction advance regime =>
    junction = framework.selectedJunction ∧
      framework.localHamiltonianReturnsAfterAt
        framework.bdgHamiltonian advance regime
  phaseAdvanceExchangesSectorsAt :=
    framework.phaseAdvanceExchangesSectorsAt
  phaseAdvanceReturnsSectorAt :=
    framework.phaseAdvanceReturnsSectorAt
  fixedSectorCurrentNotPeriodicUnderAt :=
    framework.fixedParityCurrentNotTwoPiPeriodicAt
  fixedSectorCurrentHasPeriodAt :=
    framework.fixedParityCurrentFourPiPeriodicAt
  fractionalJosephsonEffectAt :=
    framework.fractionalJosephsonEffectAt

def parityResolvedJosephsonModel
    (framework : QSHIJunctionFramework T) :
    ParityResolvedJosephsonModel
      T.Junction T.Sector T.Advance T.Regime :=
  framework.toParityResolvedFractionalJosephsonContext.selectedModel

theorem parity_resolved_josephson_model_retains_exact_paper_semantics
    (framework : QSHIJunctionFramework T) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.SelectedParityResolvedJosephsonSemanticsAt
        framework.parityResolvedJosephsonModel :=
  rfl

theorem fu_kane_inputs_realize_selected_fractional_josephson_setup
    (framework : QSHIJunctionFramework T)
    (setup : framework.FractionalResponseSetup)
    (transitionsAbsent :
      framework.parityViolatingTransitionsAbsentAt
        framework.selectedJunction framework.shortLowTemperatureRegime) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.SelectedParityResolvedJosephsonSetupAt
        framework.parityResolvedJosephsonModel := by
  have parity := setup.1
  have spectrum := parity.1
  have evenOccupation := spectrum.2.2.2.2.2.1
  have oddOccupation := spectrum.2.2.2.2.2.2.1
  have oppositeParity := spectrum.2.2.2.2.2.2.2.1
  exact
    ⟨framework.parity_resolved_josephson_model_retains_exact_paper_semantics,
      ⟨rfl, rfl, spectrum.1.2.2.2.2.2.2.1⟩,
      ⟨rfl, rfl, Or.inl ⟨rfl, evenOccupation⟩⟩,
      ⟨rfl, rfl, Or.inr ⟨rfl, oddOccupation⟩⟩,
      oppositeParity, oppositeParity,
      parity.2.1, transitionsAbsent⟩

/-!
Original author TeX lines 196-335 (manuscript pp. 2-3): matching the QSHI-edge
BdG solutions gives the Andreev spectrum
`epsilon_0(phi) = sqrt(D) Delta_0 cos(phi / 2)` and its parity-protected
zero-energy crossing. Local fermion parity forbids mixing of the two
occupation sectors; a `2pi` phase advance exchanges them while `4pi` returns a
fixed sector. Differentiating the parity-resolved energy branches then gives
opposite currents and the fractional Josephson response. The later material
and noise discussion at author TeX lines 441-461 proposes experiments but
reports no observation.
-/
def fuKaneFractionalJosephsonDerivationObtains
    (framework : QSHIJunctionFramework T) :
    FuKaneFractionalJosephsonDerivation → Prop
  | .andreevCrossingParityAnomalyAndFixedParityCurrent =>
      framework.JunctionSetup ∧
        framework.AndreevSpectrumCalculation ∧
          framework.ParityAnomalyCalculation ∧
            framework.nearDegeneracyAt
                framework.selectedJunction
                  framework.shortLowTemperatureRegime ∧
              framework.temperatureBelowInducedGapAt
                  framework.selectedJunction
                    framework.shortLowTemperatureRegime ∧
                framework.shortJunctionSingleLevelRegimeAt
                    framework.selectedJunction
                      framework.shortLowTemperatureRegime ∧
                  framework.JosephsonCurrentCalculation ∧
                    (¬framework.experimentalObservationEstablishedAt
                      framework.hgCdTeCandidate framework.selectedJunction)

theorem fu_kane_source_derivation_establishes_parity_anomaly
    (framework : QSHIJunctionFramework T)
    (source : framework.fuKaneFractionalJosephsonDerivationObtains
      .andreevCrossingParityAnomalyAndFixedParityCurrent) :
    framework.EstablishedParityAnomaly := by
  rcases source with
    ⟨junctionSetup, spectrumCalculation, parityCalculation,
      _nearDegeneracy, _lowTemperature, _shortJunction,
      _currentCalculation, _observationOpen⟩
  have spectrum :=
    framework.qshi_edge_and_proximity_define_the_parity_resolved_junction_spectrum
      junctionSetup spectrumCalculation
  exact
    framework.local_parity_and_bulk_transfer_establish_the_parity_anomaly
      spectrum parityCalculation

theorem
    fu_kane_source_derivation_derives_actual_crossing_and_four_pi_current
    (framework : QSHIJunctionFramework T)
    (source : framework.fuKaneFractionalJosephsonDerivationObtains
      .andreevCrossingParityAnomalyAndFixedParityCurrent) :
    framework.andreevEnergyValueAt framework.andreevSpectrum Real.pi = 0 /\
      (∀ phase,
        framework.branchCurrentValueAt framework.positiveBranchCurrent
            (phase + 4 * Real.pi) =
          framework.branchCurrentValueAt framework.positiveBranchCurrent phase) /\
        framework.branchCurrentValueAt framework.positiveBranchCurrent
            (Real.pi + 2 * Real.pi) ≠
          framework.branchCurrentValueAt framework.positiveBranchCurrent Real.pi := by
  rcases source with
    ⟨junctionSetup, spectrumCalculation, parityCalculation,
      nearDegeneracy, lowTemperature, shortJunction,
      currentCalculation, _observationOpen⟩
  have spectrum := framework
    |>.qshi_edge_and_proximity_define_the_parity_resolved_junction_spectrum
      junctionSetup spectrumCalculation
  have parity := framework
    |>.local_parity_and_bulk_transfer_establish_the_parity_anomaly
      spectrum parityCalculation
  have response := framework
    |>.retained_parity_branch_gives_fractional_josephson_response
      ⟨parity, nearDegeneracy, lowTemperature, shortJunction⟩
      currentCalculation
  exact
    ⟨framework.established_junction_spectrum_derives_actual_zero_energy_crossing
        spectrum,
      framework.established_fractional_response_derives_actual_four_pi_current
        response⟩

theorem
    fu_kane_source_derivation_exposes_crossing_transfer_and_branch_currents
    (framework : QSHIJunctionFramework T)
    (source : framework.fuKaneFractionalJosephsonDerivationObtains
      .andreevCrossingParityAnomalyAndFixedParityCurrent) :
    framework.zeroEnergyCrossingProtectedAt
        framework.andreevSpectrum framework.selectedJunction
          framework.shortLowTemperatureRegime ∧
      framework.qshiFluxInsertionTransfersParityAt
          framework.qshiSystem framework.selectedJunction
            framework.twoPiAdvance framework.shortLowTemperatureRegime ∧
        framework.totalFermionParityConservedAt
            framework.qshiSystem framework.selectedJunction
              framework.shortLowTemperatureRegime ∧
          framework.globalHamiltoniansPhysicallyDistinctAfterFluxAt
              framework.qshiSystem framework.twoPiAdvance
                framework.shortLowTemperatureRegime ∧
            framework.oppositeBranchCurrentsCalculatedAt
                framework.positiveBranchCurrent framework.negativeBranchCurrent
                  framework.andreevSpectrum
                    framework.shortLowTemperatureRegime ∧
              ¬framework.experimentalObservationEstablishedAt
                framework.hgCdTeCandidate framework.selectedJunction := by
  have parity :=
    framework.fu_kane_source_derivation_establishes_parity_anomaly source
  rcases source with
    ⟨_junctionSetup, _spectrumCalculation, _parityCalculation,
      nearDegeneracy, lowTemperature, shortJunction, currentCalculation,
      observationOpen⟩
  have response :=
    currentCalculation ⟨parity, nearDegeneracy, lowTemperature, shortJunction⟩
  rcases parity with
    ⟨_spectrum, _localParity, _forbidsMixing, crossingProtected,
      _localReturn, _exchange, _firstReturn, _secondReturn, transfer,
      totalParity, globalDistinct, _anomaly⟩
  exact
    ⟨crossingProtected, transfer, totalParity, globalDistinct,
      response.1, observationOpen⟩

theorem
    fu_kane_source_derivation_makes_shared_fractional_josephson_route_applicable
    (framework : QSHIJunctionFramework T)
    (source : framework.fuKaneFractionalJosephsonDerivationObtains
      .andreevCrossingParityAnomalyAndFixedParityCurrent) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.ParityResolvedFractionalJosephsonRouteApplicableAt
        framework.parityResolvedJosephsonModel := by
  have parity :=
    framework.fu_kane_source_derivation_establishes_parity_anomaly source
  rcases source with
    ⟨_junctionSetup, _spectrumCalculation, _parityCalculation,
      nearDegeneracy, lowTemperature, shortJunction, currentCalculation,
      _observationOpen⟩
  have responseSetup : framework.FractionalResponseSetup :=
    ⟨parity, nearDegeneracy, lowTemperature, shortJunction⟩
  have response := currentCalculation responseSetup
  rcases response with
    ⟨_oppositeCurrents, transitionsAbsent, _branchExchange,
      notTwoPi, fourPi, fractional, _sourceFormula⟩
  let shared := framework.toParityResolvedFractionalJosephsonContext
  have selectedSetup :=
    framework.fu_kane_inputs_realize_selected_fractional_josephson_setup
      responseSetup transitionsAbsent
  have branch :
      shared.BranchEvolutionCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _
    exact
      ⟨⟨rfl, parity.2.2.2.2.1⟩,
        parity.2.2.2.2.2.1,
        parity.2.2.2.2.2.2.1,
        parity.2.2.2.2.2.2.2.1⟩
  have current :
      shared.CurrentResponseCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact ⟨notTwoPi, fourPi⟩
  have interpretation :
      shared.FractionalJosephsonInterpretationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact fractional
  exact
    shared.setup_and_calculations_make_route_applicable
      framework.parityResolvedJosephsonModel
      framework.parity_resolved_josephson_model_retains_exact_paper_semantics
      selectedSetup.2 branch current interpretation

theorem
    fu_kane_source_derivation_realizes_source_structural_fractional_josephson_explanation
    (framework : QSHIJunctionFramework T)
    (source : framework.fuKaneFractionalJosephsonDerivationObtains
      .andreevCrossingParityAnomalyAndFixedParityCurrent) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.DirectSourceStructuralFractionalJosephsonExplanationAt
        framework.parityResolvedJosephsonModel
        .andreevCrossingParityAnomalyAndFixedParityCurrent
        framework.fuKaneFractionalJosephsonDerivationObtains :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.source_derivation_and_applicable_route_realize_source_structural_fractional_josephson_explanation
      .andreevCrossingParityAnomalyAndFixedParityCurrent
      framework.fuKaneFractionalJosephsonDerivationObtains source
      (framework
        |>.fu_kane_source_derivation_makes_shared_fractional_josephson_route_applicable
          source)

def toParityResolvedJosephsonInterpretation
    (framework : QSHIJunctionFramework T) :
    ParityResolvedJosephsonInterpretation
      FuKaneTheory FuKaneWorld
        T.Junction T.Sector T.Advance T.Regime where
  theoryUsesParityResolvedJosephsonModel := fun theory model =>
    theory = .quantumSpinHallJosephsonTheory ∧
      model = framework.parityResolvedJosephsonModel ∧
        framework.theoryUsesSelectedJunctionModelAt
          theory model.junction model.firstSector model.secondSector
            model.twoPiAdvance model.fourPiAdvance model.regime
  parityResolvedJosephsonModelRepresentsWorld := fun model world =>
    world = .selectedSQSHISJunction ∧
      model = framework.parityResolvedJosephsonModel ∧
        framework.selectedJunctionModelRepresentsWorldAt
          model.junction model.firstSector model.secondSector
            model.twoPiAdvance model.fourPiAdvance model.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedClaimAt
      theory model.junction model.firstSector model.secondSector
        model.twoPiAdvance model.fourPiAdvance model.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedClaimAt
      world model.junction model.firstSector model.secondSector
        model.twoPiAdvance model.fourPiAdvance model.regime claim

theorem local_fractional_result_establishes_shared_fractional_josephson_response
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedFractionalJosephsonResponse) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.EstablishedParityResolvedFractionalJosephsonResponseAt
        framework.parityResolvedJosephsonModel := by
  let shared := framework.toParityResolvedFractionalJosephsonContext
  have selectedSetup :=
    framework.fu_kane_inputs_realize_selected_fractional_josephson_setup
      result.1 result.2.2.1
  have parity := result.1.1
  have spectrum := parity.1
  have evenOccupation := spectrum.2.2.2.2.2.1
  have oddOccupation := spectrum.2.2.2.2.2.2.1
  have oppositeParity := spectrum.2.2.2.2.2.2.2.1
  have setup :
      shared.SelectedJunctionSetupAt
        framework.parityResolvedJosephsonModel := by
    exact selectedSetup.2
  have branch :
      shared.BranchEvolutionCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _
    exact
      ⟨⟨rfl, parity.2.2.2.2.1⟩,
        parity.2.2.2.2.2.1,
        parity.2.2.2.2.2.2.1,
        parity.2.2.2.2.2.2.2.1⟩
  have current :
      shared.CurrentResponseCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact ⟨result.2.2.2.2.1, result.2.2.2.2.2.1⟩
  have interpretation :
      shared.FractionalJosephsonInterpretationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact result.2.2.2.2.2.2.1
  exact
    shared
      |>.applicable_route_establishes_parity_resolved_fractional_response
        (shared.setup_and_calculations_make_route_applicable
          framework.parityResolvedJosephsonModel
            framework.parity_resolved_josephson_model_retains_exact_paper_semantics
              setup branch current interpretation)

theorem
    local_fractional_result_exhibits_nonvacuous_shared_fractional_josephson_response
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedFractionalJosephsonResponse) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
        framework.parityResolvedJosephsonModel :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.established_response_exhibits_nonvacuous_fractional_josephson_response
      (framework
        |>.local_fractional_result_establishes_shared_fractional_josephson_response
          result)

/-- Fu-Kane's complete parity-branch route structurally explains the response. -/
theorem
    local_fractional_result_realizes_structural_fractional_josephson_explanation
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedFractionalJosephsonResponse) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.DirectStructuralFractionalJosephsonExplanationAt
        framework.parityResolvedJosephsonModel :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.established_response_realizes_structural_fractional_josephson_explanation
      (framework
        |>.local_fractional_result_establishes_shared_fractional_josephson_response
          result)

theorem fu_kane_fractional_josephson_model_inputs_establish_grounding
    (framework : QSHIJunctionFramework T)
    (setup : framework.FractionalResponseSetup)
    (transitionsAbsent :
      framework.parityViolatingTransitionsAbsentAt
        framework.selectedJunction framework.shortLowTemperatureRegime)
    (theoryUse :
      framework.theoryUsesSelectedJunctionModelAt
        .quantumSpinHallJosephsonTheory
          framework.selectedJunction framework.evenSector framework.oddSector
            framework.twoPiAdvance framework.fourPiAdvance
              framework.shortLowTemperatureRegime)
    (worldRepresentation :
      framework.selectedJunctionModelRepresentsWorldAt
        framework.selectedJunction framework.evenSector framework.oddSector
          framework.twoPiAdvance framework.fourPiAdvance
            framework.shortLowTemperatureRegime
              .selectedSQSHISJunction)
    (theoryTransfer :
      ∀ claim,
        (framework.toParityResolvedFractionalJosephsonContext
          |>.ClaimHoldsAt framework.parityResolvedJosephsonModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .quantumSpinHallJosephsonTheory
              framework.selectedJunction framework.evenSector
                framework.oddSector framework.twoPiAdvance
                  framework.fourPiAdvance
                    framework.shortLowTemperatureRegime claim)
    (worldTransfer :
      ∀ claim,
        (framework.toParityResolvedFractionalJosephsonContext
          |>.ClaimHoldsAt framework.parityResolvedJosephsonModel claim) →
          framework.worldRealizesSharedClaimAt
            .selectedSQSHISJunction framework.selectedJunction
              framework.evenSector framework.oddSector
                framework.twoPiAdvance framework.fourPiAdvance
                  framework.shortLowTemperatureRegime claim) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.TheoryModelGroundingAt
        framework.toParityResolvedJosephsonInterpretation
          .quantumSpinHallJosephsonTheory .selectedSQSHISJunction
            framework.parityResolvedJosephsonModel := by
  let shared := framework.toParityResolvedFractionalJosephsonContext
  apply
    shared.theory_model_inputs_establish_grounding
      framework.toParityResolvedJosephsonInterpretation
  · exact framework.fu_kane_inputs_realize_selected_fractional_josephson_setup
      setup transitionsAbsent
  · exact ⟨rfl, rfl, theoryUse⟩
  · exact ⟨rfl, rfl, worldRepresentation⟩
  · exact theoryTransfer
  · exact worldTransfer

theorem local_fractional_result_establishes_grounded_shared_response
    (framework : QSHIJunctionFramework T)
    (result : framework.EstablishedFractionalJosephsonResponse)
    (theoryUse :
      framework.theoryUsesSelectedJunctionModelAt
        .quantumSpinHallJosephsonTheory
          framework.selectedJunction framework.evenSector framework.oddSector
            framework.twoPiAdvance framework.fourPiAdvance
              framework.shortLowTemperatureRegime)
    (worldRepresentation :
      framework.selectedJunctionModelRepresentsWorldAt
        framework.selectedJunction framework.evenSector framework.oddSector
          framework.twoPiAdvance framework.fourPiAdvance
            framework.shortLowTemperatureRegime
              .selectedSQSHISJunction)
    (theoryTransfer :
      ∀ claim,
        (framework.toParityResolvedFractionalJosephsonContext
          |>.ClaimHoldsAt framework.parityResolvedJosephsonModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .quantumSpinHallJosephsonTheory
              framework.selectedJunction framework.evenSector
                framework.oddSector framework.twoPiAdvance
                  framework.fourPiAdvance
                    framework.shortLowTemperatureRegime claim)
    (worldTransfer :
      ∀ claim,
        (framework.toParityResolvedFractionalJosephsonContext
          |>.ClaimHoldsAt framework.parityResolvedJosephsonModel claim) →
          framework.worldRealizesSharedClaimAt
            .selectedSQSHISJunction framework.selectedJunction
              framework.evenSector framework.oddSector
                framework.twoPiAdvance framework.fourPiAdvance
                  framework.shortLowTemperatureRegime claim) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
        framework.toParityResolvedJosephsonInterpretation
          .quantumSpinHallJosephsonTheory .selectedSQSHISJunction
            framework.parityResolvedJosephsonModel := by
  let shared := framework.toParityResolvedFractionalJosephsonContext
  have established :=
    framework
      |>.local_fractional_result_establishes_shared_fractional_josephson_response
        result
  exact
    shared.established_response_and_grounding_establish_grounded_result
      framework.toParityResolvedJosephsonInterpretation
      established
      (framework
        |>.fu_kane_fractional_josephson_model_inputs_establish_grounding
          result.1 result.2.2.1 theoryUse worldRepresentation
            theoryTransfer worldTransfer)

theorem grounded_fu_kane_response_transfers_every_shared_claim
    (framework : QSHIJunctionFramework T)
    (grounded :
      framework.toParityResolvedFractionalJosephsonContext
        |>.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
          framework.toParityResolvedJosephsonInterpretation
            .quantumSpinHallJosephsonTheory .selectedSQSHISJunction
              framework.parityResolvedJosephsonModel) :
    ∀ claim,
      (framework.toParityResolvedFractionalJosephsonContext
        |>.toTheoryModelContext
          framework.toParityResolvedJosephsonInterpretation
        |>.theoryEntails
          (ParityResolvedFractionalJosephsonContext.theoryAt
            .quantumSpinHallJosephsonTheory
              framework.parityResolvedJosephsonModel)
          claim ()) ∧
        (framework.toParityResolvedFractionalJosephsonContext
          |>.toTheoryModelContext
            framework.toParityResolvedJosephsonInterpretation
          |>.trueIn
            (ParityResolvedFractionalJosephsonContext.worldAt
              .selectedSQSHISJunction framework.parityResolvedJosephsonModel)
            claim ()) :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.grounded_response_transfers_every_claim_to_theory_and_world
      framework.toParityResolvedJosephsonInterpretation grounded

namespace Countermodels

structure ReducedFuKaneParityModel where
  paritySectorCount : Nat
  parityViolatingTransitionCount : Nat
  localHamiltonianPeriod : Nat
  branchCurrentPeriod : Nat
  crossingGap : Real

def twoParityStatesAvailable
    (model : ReducedFuKaneParityModel) : Prop :=
  model.paritySectorCount = 2

def localParityConserved
    (model : ReducedFuKaneParityModel) : Prop :=
  model.parityViolatingTransitionCount = 0

def crossingProtected
    (model : ReducedFuKaneParityModel) : Prop :=
  localParityConserved model ∧ model.crossingGap = 0

def localHamiltonianIsTwoPiPeriodic
    (model : ReducedFuKaneParityModel) : Prop :=
  model.localHamiltonianPeriod = 2

def currentIsTwoPiPeriodic
    (model : ReducedFuKaneParityModel) : Prop :=
  model.branchCurrentPeriod = 2

def twoParityStatesWithoutConservation :
    ReducedFuKaneParityModel :=
  { paritySectorCount := 2
    parityViolatingTransitionCount := 1
    localHamiltonianPeriod := 2
    branchCurrentPeriod := 2
    crossingGap := 1 }

def localReturnWithFractionalBranch :
    ReducedFuKaneParityModel :=
  { paritySectorCount := 2
    parityViolatingTransitionCount := 0
    localHamiltonianPeriod := 2
    branchCurrentPeriod := 4
    crossingGap := 0 }

structure ReducedFuKaneNoiseProposalModel where
  proposedMeasurementCount : Nat
  predictedNoiseValue : Real
  completedObservationCount : Nat

def noisePredictionProposed
    (model : ReducedFuKaneNoiseProposalModel) : Prop :=
  0 < model.proposedMeasurementCount ∧
    0 < model.predictedNoiseValue

def observationEstablished
    (model : ReducedFuKaneNoiseProposalModel) : Prop :=
  0 < model.completedObservationCount

def noisePredictionWithoutObservation :
    ReducedFuKaneNoiseProposalModel :=
  { proposedMeasurementCount := 1
    predictedNoiseValue := 1
    completedObservationCount := 0 }

theorem two_parity_states_without_conservation_do_not_protect_the_crossing :
    twoParityStatesAvailable twoParityStatesWithoutConservation ∧
      ¬localParityConserved twoParityStatesWithoutConservation ∧
        ¬crossingProtected twoParityStatesWithoutConservation := by
  norm_num [twoParityStatesAvailable, localParityConserved,
    crossingProtected, twoParityStatesWithoutConservation]

theorem a_two_pi_periodic_local_hamiltonian_does_not_make_the_branch_current_two_pi_periodic :
    localHamiltonianIsTwoPiPeriodic localReturnWithFractionalBranch ∧
      ¬currentIsTwoPiPeriodic localReturnWithFractionalBranch := by
  norm_num [localHamiltonianIsTwoPiPeriodic, currentIsTwoPiPeriodic,
    localReturnWithFractionalBranch]

theorem a_noise_prediction_does_not_establish_experimental_observation :
    noisePredictionProposed noisePredictionWithoutObservation ∧
      ¬observationEstablished noisePredictionWithoutObservation := by
  norm_num [noisePredictionProposed, observationEstablished,
    noisePredictionWithoutObservation]

end Countermodels


/-! The actual operator normalization and parity blocks in author-TeX equation (5). -/
noncomputable section

open FermionicModeAlgebra

def firstSourceMajorana {Basis : Type*} (annihilation : Operator Basis) : Operator Basis :=
  (1 / 2 : Complex) • (MajoranaPair.ofFermion annihilation).first

def secondSourceMajorana {Basis : Type*} (annihilation : Operator Basis) : Operator Basis :=
  (1 / 2 : Complex) • (MajoranaPair.ofFermion annihilation).second

def shortJunctionPairData {Basis : Type*}
    (readout : ShortJunctionJosephsonFormulaReadout) (phase : Real)
    (annihilation : Operator Basis) : FiniteMajoranaParity.Data Basis where
  pair := MajoranaPair.ofFermion annihilation
  splitting := readout.andreevEnergyValueAt phase

theorem source_majorana_halves_have_quarter_identity_squares
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    firstSourceMajorana annihilation * firstSourceMajorana annihilation =
        (1 / 4 : Complex) • (1 : Operator Basis) ∧
      secondSourceMajorana annihilation * secondSourceMajorana annihilation =
        (1 / 4 : Complex) • (1 : Operator Basis) :=
  MajoranaPair.actual_majorana_pair_has_source_scaled_squares _
    (MajoranaPair.canonical_fermion_gives_actual_majorana_pair annihilation canonical)

theorem source_equation_five_follows_from_the_actual_fermion_algebra
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation)
    (energy : Real) :
    (2 * Complex.I * (energy : Complex)) •
        (firstSourceMajorana annihilation * secondSourceMajorana annihilation) =
      (energy : Complex) •
        (star annihilation * annihilation - (1 / 2 : Complex) • (1 : Operator Basis)) := by
  rw [← MajoranaPair.effective_pair_hamiltonian_is_the_number_splitting annihilation canonical energy]
  simp only [firstSourceMajorana, secondSourceMajorana, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, MajoranaPair.effectiveHamiltonian]
  congr 1
  ring

theorem actual_andreev_fermion_realizes_nonvacuous_parity_sectors
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis] [Nonempty Basis]
    (readout : ShortJunctionJosephsonFormulaReadout) (phase : Real)
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    (shortJunctionPairData readout phase annihilation).NonvacuousEffectiveParityPairAt :=
  FiniteMajoranaParity.Data.canonical_majorana_pair_realizes_nonvacuous_effective_parity _
    (MajoranaPair.canonical_fermion_realizes_nonvacuous_majorana_pair annihilation canonical)

theorem source_occupation_energies_are_actual_parity_blocks
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis] [Nonempty Basis]
    (readout : ShortJunctionJosephsonFormulaReadout)
    (source : readout.EquationFiveOccupationHamiltonianAt)
    (phase : Real) (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    let data := shortJunctionPairData readout phase annihilation
    data.hamiltonian * data.positiveProjector =
        (readout.emptyBranchHamiltonianValueAt phase : Complex) • data.positiveProjector ∧
      data.hamiltonian * data.negativeProjector =
        (readout.occupiedBranchHamiltonianValueAt phase : Complex) • data.negativeProjector := by
  have actual := actual_andreev_fermion_realizes_nonvacuous_parity_sectors
    readout phase annihilation canonical
  have emptyValue : readout.emptyBranchHamiltonianValueAt phase =
      -(readout.andreevEnergyValueAt phase / 2) := by
    rw [source.2.2.1 phase, source.1]
    norm_num
    ring
  have occupiedValue : readout.occupiedBranchHamiltonianValueAt phase =
      readout.andreevEnergyValueAt phase / 2 := by
    rw [source.2.2.2 phase, source.2.1]
    norm_num
    ring
  constructor
  · simpa [emptyValue, shortJunctionPairData] using actual.2.2.2.2.2.1
  · simpa [occupiedValue, shortJunctionPairData] using actual.2.2.2.2.2.2

def SelectedZeroModeOperatorRepresentationAt
    {Orbital Basis : Type*} [Fintype Orbital] [Fintype Basis]
    [DecidableEq Orbital] [DecidableEq Basis]
    (framework : QSHIJunctionFramework T) (family : Family Orbital Basis)
    (coefficients : Coefficients Orbital) : Prop :=
  framework.modeSelfConjugate framework.interfaceMajoranaMode ↔
    SelfConjugateAt (family.linearOperator coefficients)

/-- The selected self-conjugate representative is explicit; a zero eigenvalue alone is insufficient. -/
theorem actual_selected_operator_supplies_the_bdg_self_conjugacy_identification
    {Orbital Basis : Type*} [Fintype Orbital] [Fintype Basis]
    [DecidableEq Orbital] [DecidableEq Basis] [Nonempty Basis]
    (framework : QSHIJunctionFramework T) (family : Family Orbital Basis)
    (coefficients : Coefficients Orbital)
    (representation : framework.SelectedZeroModeOperatorRepresentationAt family coefficients)
    (canonical : family.CARAt) (conjugate : coefficients.SelfConjugateCoefficientsAt)
    (nonzero : ∃ orbital, coefficients.annihilation orbital ≠ 0) :
    framework.BdGZeroModeSelfConjugacyIdentification ∧
      family.NonvacuousLinearMajoranaAt coefficients := by
  have actual := family.conjugate_nonzero_weights_realize_an_actual_majorana
    canonical coefficients conjugate nonzero
  refine ⟨?_, actual⟩
  intro _setup _ssh _particleHole _zeroEnergy
  exact representation.mpr actual.2.2.2.2

namespace Countermodels

theorem source_half_majorana_normalization_is_not_kitaev_unit_normalization :
    let annihilation := FermionicModeAlgebra.Countermodels.oneOrbital
    CanonicalFermionAt annihilation ∧
      firstSourceMajorana annihilation * firstSourceMajorana annihilation =
        (1 / 4 : Complex) • (1 : Operator (Fin 2)) ∧
      firstSourceMajorana annihilation * firstSourceMajorana annihilation ≠
        (1 : Operator (Fin 2)) := by
  have canonical := FermionicModeAlgebra.Countermodels.actual_one_orbital_car
  have square := (source_majorana_halves_have_quarter_identity_squares _ canonical).1
  refine ⟨canonical, square, ?_⟩
  intro unit
  have entry := congrArg (fun matrix : Operator (Fin 2) => matrix 0 0) (square.symm.trans unit)
  norm_num at entry

end Countermodels


end


end QSHIJunctionFramework

end PhysicsLogic.Papers.FuKane2009
