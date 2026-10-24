import PhysicsLogic.Framework.AdiabaticCycleTransportQuantization
import PhysicsLogic.Paradigm.ProtectedPredictionTransfer
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Laughlin 1981

This module parses R. B. Laughlin's *Quantized Hall Conductivity in Two
Dimensions*. It separates the loop and mobility-gap setup, current as an
energy derivative, the ideal one-particle flux calculation, the dirty
interacting adiabatic extension, edge equilibration, and the qualified error
assessment.

Landau-level algebra, flux differentiation, the many-body no-excitation
argument, and integer edge transfer remain proposition-valued calculation
contracts. The printed ideal-state formulas and signed finite-resistance
correction are retained as real-valued source equations; Lean checks their
logical composition and the paper's adiabatic-cycle transport realization.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.LaughlinHall1981

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ProtectedPredictionTransfer
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uFamily uParameterSpace uCycle uSector uTransport
  uEnergy uCurrent uVoltage uConductance uResistance uRegime

inductive LaughlinTheory where
  | gaugeInvariantQuantumTransport

inductive LaughlinWorld where
  | selectedHallRibbon

/-- Source-native derivation selected from Laughlin's flux-insertion route. -/
inductive LaughlinTransportDerivation where
  | fluxInsertionGaugeReturnAndMobilityGap
deriving DecidableEq, Repr

structure LaughlinTypes where
  Description : Type uDescription
  System : Type uSystem
  Family : Type uFamily
  ParameterSpace : Type uParameterSpace
  Cycle : Type uCycle
  Sector : Type uSector
  Transport : Type uTransport
  Energy : Type uEnergy
  Current : Type uCurrent
  Voltage : Type uVoltage
  Conductance : Type uConductance
  Resistance : Type uResistance
  Regime : Type uRegime

/--
Selected scalar readout of the ideal Landau-gauge state-center and energy
formulas on original p. 5633. The paper's Hamiltonian and wavefunctions are
operator- and function-valued; this readout keeps the real quantities used in
equations (7)-(9) for one selected Landau state without claiming to solve the
harmonic-oscillator equation.
-/
structure IdealStateCenterEnergyFormulaReadout where
  effectiveMassValue : Real
  cyclotronFrequencyValue : Real
  reducedPlanckConstantValue : Real
  waveNumberValue : Real
  electronChargeValue : Real
  electricFieldValue : Real
  magneticFieldValue : Real
  speedOfLightValue : Real
  landauLevelIndexValue : Nat
  initialStateCenterValue : Real
  vectorPotentialIncrementValue : Real
  shiftedStateCenterValue : Real
  initialStateEnergyValue : Real
  shiftedStateEnergyValue : Real

namespace IdealStateCenterEnergyFormulaReadout

/--
The selected scalar denominators and physical constants lie in Laughlin's
intended ideal effective-mass regime.
-/
def FormulaDomainAt
    (readout : IdealStateCenterEnergyFormulaReadout) : Prop :=
  0 < readout.effectiveMassValue ∧
    0 < readout.cyclotronFrequencyValue ∧
      0 < readout.electronChargeValue ∧
        0 < readout.speedOfLightValue ∧
          0 < readout.magneticFieldValue

/--
Original p. 5633, equation (7):
`y_0 = omega_c^-1 (hbar k / m* - c E_0 / H_0)`.
-/
def EquationSevenAt
    (readout : IdealStateCenterEnergyFormulaReadout) : Prop :=
  readout.initialStateCenterValue =
    1 / readout.cyclotronFrequencyValue *
      (readout.reducedPlanckConstantValue * readout.waveNumberValue /
          readout.effectiveMassValue -
        readout.speedOfLightValue * readout.electricFieldValue /
          readout.magneticFieldValue)

/--
Original p. 5633, equation (8): a uniform vector-potential increment shifts
the selected state center by `-Delta A / H_0`.
-/
def EquationEightAt
    (readout : IdealStateCenterEnergyFormulaReadout) : Prop :=
  readout.shiftedStateCenterValue =
    readout.initialStateCenterValue -
      readout.vectorPotentialIncrementValue / readout.magneticFieldValue

/--
The right-hand side of original p. 5633, equation (9), evaluated at one
selected state center.
-/
noncomputable def EquationNineEnergyValueAt
    (readout : IdealStateCenterEnergyFormulaReadout)
    (stateCenter : Real) : Real :=
  ((readout.landauLevelIndexValue : Real) + 1 / 2) *
      readout.reducedPlanckConstantValue *
        readout.cyclotronFrequencyValue +
    readout.electronChargeValue * readout.electricFieldValue * stateCenter +
      1 / 2 * readout.effectiveMassValue *
        (readout.speedOfLightValue * readout.electricFieldValue /
          readout.magneticFieldValue) ^ 2

/--
Original p. 5633, equation (9), retained before and after the equation-(8)
center shift. The source sentence immediately after equation (9) applies the
same displayed energy formula to the shifted center.
-/
def EquationNineAt
    (readout : IdealStateCenterEnergyFormulaReadout) : Prop :=
  readout.initialStateEnergyValue =
      readout.EquationNineEnergyValueAt readout.initialStateCenterValue ∧
    readout.shiftedStateEnergyValue =
      readout.EquationNineEnergyValueAt readout.shiftedStateCenterValue

/-- The complete selected source-formula package from equations (7)-(9). -/
def SourceFormulaAt
    (readout : IdealStateCenterEnergyFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationSevenAt ∧
      readout.EquationEightAt ∧
        readout.EquationNineAt

/--
The source's statement that equation (9) changes linearly with the uniform
vector-potential increment is a checked consequence of equations (8)-(9).
-/
theorem equation_eight_and_nine_make_energy_shift_linear
    (readout : IdealStateCenterEnergyFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equationEight : readout.EquationEightAt)
    (equationNine : readout.EquationNineAt) :
    readout.shiftedStateEnergyValue =
      readout.initialStateEnergyValue -
        readout.electronChargeValue * readout.electricFieldValue *
          readout.vectorPotentialIncrementValue /
            readout.magneticFieldValue := by
  rcases domain with
    ⟨_positiveMass, _positiveFrequency, _positiveCharge, _positiveSpeed,
      positiveField⟩
  rcases equationNine with ⟨initialEnergy, shiftedEnergy⟩
  rw [shiftedEnergy, initialEnergy, equationEight]
  unfold EquationNineEnergyValueAt
  field_simp [ne_of_gt positiveField]
  ring

theorem source_formula_retains_equations_seven_through_nine_and_linear_shift
    (readout : IdealStateCenterEnergyFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.EquationSevenAt ∧
      readout.EquationEightAt ∧
        readout.EquationNineAt ∧
          readout.shiftedStateEnergyValue =
            readout.initialStateEnergyValue -
              readout.electronChargeValue * readout.electricFieldValue *
                readout.vectorPotentialIncrementValue /
                  readout.magneticFieldValue := by
  rcases formula with
    ⟨domain, equationSeven, equationEight, equationNine⟩
  exact
    ⟨equationSeven, equationEight, equationNine,
      readout.equation_eight_and_nine_make_energy_shift_linear
        domain equationEight equationNine⟩

namespace Countermodels

def wrongNamedLandauGaugeReadout : IdealStateCenterEnergyFormulaReadout where
  effectiveMassValue := 1
  cyclotronFrequencyValue := 1
  reducedPlanckConstantValue := 1
  waveNumberValue := 0
  electronChargeValue := 1
  electricFieldValue := 1
  magneticFieldValue := 1
  speedOfLightValue := 1
  landauLevelIndexValue := 0
  initialStateCenterValue := 0
  vectorPotentialIncrementValue := 1
  shiftedStateCenterValue := -1
  initialStateEnergyValue := 0
  shiftedStateEnergyValue := 0

def NamedLandauGaugeStateShiftAt
    (readout : IdealStateCenterEnergyFormulaReadout) : Prop :=
  readout.FormulaDomainAt

/--
A named Landau-gauge state shift does not supply the printed center and energy
formulas or their linear-energy consequence.
-/
theorem
    named_landau_gauge_shift_does_not_supply_equations_seven_through_nine :
    NamedLandauGaugeStateShiftAt wrongNamedLandauGaugeReadout ∧
      ¬wrongNamedLandauGaugeReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedLandauGaugeStateShiftAt, FormulaDomainAt,
      wrongNamedLandauGaugeReadout]
  · norm_num [SourceFormulaAt, FormulaDomainAt, EquationSevenAt,
      EquationEightAt, EquationNineAt, EquationNineEnergyValueAt,
      wrongNamedLandauGaugeReadout]

end Countermodels

end IdealStateCenterEnergyFormulaReadout

/--
Original p. 5633, equation (12), retains an ideal Hall resistance, normal
resistance per square, signed Hall-resistance change, and measured result.
The source states explicitly that the measured Hall resistance is too small.
-/
structure HallResistanceCorrectionFormulaReadout where
  idealHallResistanceValue : Real
  normalResistancePerSquareValue : Real
  hallResistanceChangeValue : Real
  measuredHallResistanceValue : Real

namespace HallResistanceCorrectionFormulaReadout

def FormulaDomainAt
    (readout : HallResistanceCorrectionFormulaReadout) : Prop :=
  0 < readout.idealHallResistanceValue ∧
    0 < readout.normalResistancePerSquareValue

/-- Original equation (12): `|Delta R_H / R_H| = (R_H / R)^2`. -/
def EquationTwelveAt
    (readout : HallResistanceCorrectionFormulaReadout) : Prop :=
  |readout.hallResistanceChangeValue / readout.idealHallResistanceValue| =
    (readout.idealHallResistanceValue /
      readout.normalResistancePerSquareValue) ^ 2

/-- The sentence preceding equation (12) fixes the sign left open by `abs`. -/
def MeasuredHallResistanceReducedAt
    (readout : HallResistanceCorrectionFormulaReadout) : Prop :=
  readout.measuredHallResistanceValue =
      readout.idealHallResistanceValue + readout.hallResistanceChangeValue ∧
    readout.measuredHallResistanceValue < readout.idealHallResistanceValue

def SourceFormulaAt
    (readout : HallResistanceCorrectionFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationTwelveAt ∧
      readout.MeasuredHallResistanceReducedAt

theorem equation_twelve_and_reduction_determine_signed_hall_deficit
    (readout : HallResistanceCorrectionFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.hallResistanceChangeValue =
      -(readout.idealHallResistanceValue ^ 3 /
        readout.normalResistancePerSquareValue ^ 2) := by
  rcases formula with ⟨⟨positiveHall, positiveNormal⟩, magnitude,
    ⟨measured, reduced⟩⟩
  have negativeChange : readout.hallResistanceChangeValue < 0 := by
    linarith
  unfold EquationTwelveAt at magnitude
  rw [abs_of_neg (div_neg_of_neg_of_pos negativeChange positiveHall)]
    at magnitude
  field_simp [ne_of_gt positiveHall, ne_of_gt positiveNormal] at magnitude ⊢
  nlinarith

namespace Countermodels

def originalEquationTwelveReadout : HallResistanceCorrectionFormulaReadout where
  idealHallResistanceValue := 2
  normalResistancePerSquareValue := 4
  hallResistanceChangeValue := -(1 / 2)
  measuredHallResistanceValue := 3 / 2

theorem original_equation_twelve_has_a_physical_nonzero_witness :
    originalEquationTwelveReadout.SourceFormulaAt ∧
      originalEquationTwelveReadout.hallResistanceChangeValue ≠ 0 := by
  norm_num [SourceFormulaAt, FormulaDomainAt, EquationTwelveAt,
    MeasuredHallResistanceReducedAt, originalEquationTwelveReadout]

def reducedHallResistanceWithWrongMagnitude :
    HallResistanceCorrectionFormulaReadout :=
  { originalEquationTwelveReadout with
    hallResistanceChangeValue := -1
    measuredHallResistanceValue := 1 }

def positiveEquationTwelveCorrection :
    HallResistanceCorrectionFormulaReadout :=
  { originalEquationTwelveReadout with
    hallResistanceChangeValue := 1 / 2
    measuredHallResistanceValue := 5 / 2 }

theorem finite_normal_resistance_and_hall_deficit_do_not_supply_equation_twelve :
    reducedHallResistanceWithWrongMagnitude.FormulaDomainAt ∧
      reducedHallResistanceWithWrongMagnitude.MeasuredHallResistanceReducedAt ∧
        ¬reducedHallResistanceWithWrongMagnitude.EquationTwelveAt := by
  norm_num [FormulaDomainAt, MeasuredHallResistanceReducedAt,
    EquationTwelveAt, reducedHallResistanceWithWrongMagnitude,
    originalEquationTwelveReadout]
  rfl

theorem equation_twelve_magnitude_does_not_determine_the_source_deficit_sign :
    positiveEquationTwelveCorrection.FormulaDomainAt ∧
      positiveEquationTwelveCorrection.EquationTwelveAt ∧
        ¬positiveEquationTwelveCorrection.MeasuredHallResistanceReducedAt := by
  norm_num [FormulaDomainAt, EquationTwelveAt,
    MeasuredHallResistanceReducedAt, positiveEquationTwelveCorrection,
    originalEquationTwelveReadout]

end Countermodels

end HallResistanceCorrectionFormulaReadout

/-- Paper-local physical vocabulary and unresolved calculations. -/
structure HallTransportFramework (T : LaughlinTypes) where
  selectedDescription : T.Description
  loopSystem : T.System
  stripSystem : T.System
  fluxHamiltonianFamily : T.Family
  fluxParameterSpace : T.ParameterSpace
  oneFluxQuantumCycle : T.Cycle
  mobilityGapSector : T.Sector
  localizedSector : T.Sector
  extendedSector : T.Sector
  transferredCharge : T.Transport
  electronChargeUnit : T.Transport
  transferredElectronNumber : Int
  totalElectronicEnergy : T.Energy
  totalLoopCurrent : T.Current
  edgePotentialDrop : T.Voltage
  hallConductance : T.Conductance
  normalResistance : T.Resistance
  hallResistanceCorrection : T.Resistance
  bulkRegime : T.Regime
  idealRegime : T.Regime
  edgeRegime : T.Regime
  finiteTemperatureRegime : T.Regime

  transportValueAt : T.Transport → Real
  currentValueAt : T.Current → Real
  voltageValueAt : T.Voltage → Real
  conductanceValueAt : T.Conductance → Real
  resistanceValueAt : T.Resistance → Real
  measuredHallResistanceValue : Real
  planckConstantValue : Real
  speedOfLightValue : Real
  fluxQuantumValue : Real
  selectedIdealStateCenterEnergyFormulaReadout :
    IdealStateCenterEnergyFormulaReadout
  selectedHallResistanceCorrectionFormulaReadout :
    HallResistanceCorrectionFormulaReadout

  validity : ValidityContext T.Description T.Regime
  twoDimensionalRibbonBentIntoLoopAt : T.System → T.Regime → Prop
  normalMagneticFieldThreadsRibbonAt : T.System → T.Regime → Prop
  disorderBroadensLandauLevelsAt : T.System → T.Regime → Prop
  extendedStatesSeparatedByLocalizedTailsAt :
    T.System → T.Sector → T.Sector → T.Regime → Prop
  localFermiLevelEverywhereInMobilityGapAt :
    T.System → T.Sector → T.Regime → Prop

  familyDescribesSystemAt : T.Family → T.System → T.Regime → Prop
  familyDependsOnParametersAt :
    T.Family → T.ParameterSpace → T.Regime → Prop
  cycleLiesInParameterSpaceAt :
    T.Cycle → T.ParameterSpace → T.Regime → Prop
  oneFluxQuantumReturnsFamilyByGaugeAt :
    T.Family → T.Cycle → T.Regime → Prop
  sectorSelectedAt : T.Sector → T.System → T.Regime → Prop
  mobilityGapIsolatesSectorAlongCycleAt :
    T.Sector → T.Family → T.Cycle → T.Regime → Prop
  fluxCycleSlowEnoughAt : T.Family → T.Cycle → T.Regime → Prop
  sectorAdiabaticallyFollowedAt :
    T.Sector → T.Family → T.Cycle → T.Regime → Prop
  integratedChargeTransferCalculatedAt :
    T.Family → T.Sector → T.Cycle → T.Transport → T.Regime → Prop
  integerElectronTransferCalculatedAt :
    T.Family → T.Sector → T.Cycle → Int → T.Regime → Prop
  chargeEqualsElectronUnitsAt :
    T.Transport → T.Transport → Int → T.Regime → Prop

  currentIsAdiabaticFluxDerivativeOfEnergyAt :
    T.Current → T.Energy → T.Family → T.Regime → Prop
  localizedSectorChangesOnlyByGaugePhaseAt :
    T.Sector → T.Family → T.Regime → Prop
  localizedSectorCarriesNoLoopCurrentAt :
    T.Sector → T.Current → T.Regime → Prop
  extendedSectorHasLongRangePhaseCoherenceAt :
    T.Sector → T.System → T.Regime → Prop

  idealEffectiveMassHamiltonianSelectedAt :
    T.Family → T.System → T.Regime → Prop
  landauGaugeCalculationShiftsStateCentersAt :
    T.Family → T.Cycle → T.Regime → Prop
  stateEnergyChangesLinearlyUnderFluxAt :
    T.Energy → T.Family → T.Cycle → T.Regime → Prop
  idealFluxCycleTransfersIntegerElectronsAt :
    T.System → T.Cycle → Int → T.Regime → Prop

  edgeGapCollapsesAt : T.System → T.Regime → Prop
  injectedParticlesThermalizeAtLocalFermiLevelAt :
    T.System → T.Regime → Prop
  isothermalFluxDerivativeMatchesBulkAdiabaticDerivativeAt :
    T.System → T.Family → T.Regime → Prop
  fluxInsertionPumpsBetweenEdgeFermiLevelsAt :
    T.System → T.Cycle → T.Regime → Prop
  edgeEffectsPreserveBulkQuantizationAt :
    T.System → T.Conductance → T.Regime → Prop

  possibleFluxDependenceUnresolvedAt : T.System → T.Regime → Prop
  ringToStripSubstitutionUnresolvedAt : T.System → T.System → T.Regime → Prop
  tunnelingEffectsUnresolvedAt : T.System → T.Regime → Prop
  thermalActivationToMobilityEdgeProposedAt :
    T.System → T.Regime → Prop
  finiteNormalResistanceCalculatedAt : T.Resistance → T.Regime → Prop
  hallResistanceCorrectionCalculatedAt :
    T.Resistance → T.Resistance → T.Regime → Prop
  dominantThermalErrorClaimIsSpeculativeAt : T.System → T.Regime → Prop

  theoryUsesTransportModel :
    LaughlinTheory →
      AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → Prop
  transportModelRepresentsWorld :
    AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → LaughlinWorld → Prop
  theoryClaim :
    LaughlinTheory →
      AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → AdiabaticCycleTransportClaim → Prop
  physicalClaim :
    LaughlinWorld →
      AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → AdiabaticCycleTransportClaim → Prop

namespace HallTransportFramework

variable {T : LaughlinTypes}

/--
Equation (12) is about the reciprocal of the selected Hall conductance, the
same selected normal resistance and signed correction, and the actual
finite-temperature Hall-resistance readout.
-/
def SelectedHallResistanceCorrectionFormulaAt
    (framework : HallTransportFramework T) : Prop :=
  let readout := framework.selectedHallResistanceCorrectionFormulaReadout
  readout.idealHallResistanceValue =
      1 / framework.conductanceValueAt framework.hallConductance ∧
    readout.normalResistancePerSquareValue =
        framework.resistanceValueAt framework.normalResistance ∧
      readout.hallResistanceChangeValue =
          framework.resistanceValueAt framework.hallResistanceCorrection ∧
        readout.measuredHallResistanceValue =
            framework.measuredHallResistanceValue ∧
          readout.SourceFormulaAt

theorem selected_hall_correction_retains_equation_twelve_and_negative_deficit
    (framework : HallTransportFramework T)
    (selected : framework.SelectedHallResistanceCorrectionFormulaAt) :
    framework.selectedHallResistanceCorrectionFormulaReadout.EquationTwelveAt ∧
      framework.selectedHallResistanceCorrectionFormulaReadout.hallResistanceChangeValue =
        -(framework.selectedHallResistanceCorrectionFormulaReadout.idealHallResistanceValue ^ 3 /
          framework.selectedHallResistanceCorrectionFormulaReadout.normalResistancePerSquareValue ^ 2) := by
  rcases selected with ⟨_, _, _, _, formula⟩
  exact ⟨formula.2.1,
    framework.selectedHallResistanceCorrectionFormulaReadout
      |>.equation_twelve_and_reduction_determine_signed_hall_deficit formula⟩

/--
The selected equation-(7)-(9) readout uses the same electron-charge unit and
speed of light as the equation-(11) conductance layer.
-/
def SelectedIdealStateCenterEnergyFormulaAt
    (framework : HallTransportFramework T) : Prop :=
  framework.selectedIdealStateCenterEnergyFormulaReadout.electronChargeValue =
      framework.transportValueAt framework.electronChargeUnit ∧
    framework.selectedIdealStateCenterEnergyFormulaReadout.speedOfLightValue =
      framework.speedOfLightValue ∧
      framework.selectedIdealStateCenterEnergyFormulaReadout.SourceFormulaAt

theorem
    selected_ideal_state_center_energy_formula_retains_equations_seven_through_nine :
    (framework : HallTransportFramework T) →
      framework.SelectedIdealStateCenterEnergyFormulaAt →
        framework.selectedIdealStateCenterEnergyFormulaReadout.EquationSevenAt ∧
          framework.selectedIdealStateCenterEnergyFormulaReadout.EquationEightAt ∧
            framework.selectedIdealStateCenterEnergyFormulaReadout.EquationNineAt ∧
              framework.selectedIdealStateCenterEnergyFormulaReadout.shiftedStateEnergyValue =
                framework.selectedIdealStateCenterEnergyFormulaReadout.initialStateEnergyValue -
                  framework.selectedIdealStateCenterEnergyFormulaReadout.electronChargeValue *
                    framework.selectedIdealStateCenterEnergyFormulaReadout.electricFieldValue *
                      framework.selectedIdealStateCenterEnergyFormulaReadout.vectorPotentialIncrementValue /
                        framework.selectedIdealStateCenterEnergyFormulaReadout.magneticFieldValue := by
  intro framework selected
  exact
    framework.selectedIdealStateCenterEnergyFormulaReadout
      |>.source_formula_retains_equations_seven_through_nine_and_linear_shift
        selected.2.2

/--
Original p. 5633: the one-flux-quantum increment is `DeltaPhi = hc/e` for
the selected electron-charge unit.
-/
def OneFluxQuantumValueAt
    (framework : HallTransportFramework T)
    (chargeUnit : T.Transport) : Prop :=
  framework.fluxQuantumValue =
    framework.planckConstantValue * framework.speedOfLightValue /
      framework.transportValueAt chargeUnit

/-- The integer Hall coefficient `n e^2 / h` appearing in Eq. (11). -/
def integerHallCoefficientValueAt
    (framework : HallTransportFramework T)
    (electronNumber : Int) (chargeUnit : T.Transport) : Real :=
  (electronNumber : Real) * framework.transportValueAt chargeUnit ^ 2 /
    framework.planckConstantValue

/--
Original p. 5633, Eq. (11): an integer edge transfer first gives the current
through the flux quantum. The positivity hypotheses keep the physical
constants and charge magnitude in the source's intended regime; the second
displayed form is derived below from `DeltaPhi = hc/e`.
-/
def integerTransferYieldsHallCurrentLawAt
    (framework : HallTransportFramework T)
    (electronNumber : Int) (chargeUnit : T.Transport)
    (voltage : T.Voltage) (current : T.Current) (regime : T.Regime) : Prop :=
  framework.validity.validAt framework.selectedDescription regime ∧
    0 < framework.planckConstantValue ∧
      0 < framework.speedOfLightValue ∧
        0 < framework.transportValueAt chargeUnit ∧
          framework.OneFluxQuantumValueAt chargeUnit ∧
            framework.currentValueAt current =
              framework.speedOfLightValue * (electronNumber : Real) *
                framework.transportValueAt chargeUnit *
                  framework.voltageValueAt voltage /
                    framework.fluxQuantumValue

/--
The Hall-conductance claim is not an opaque quantization label: it is the
selected real conductance value `n e^2 / h` in a valid regime.
-/
def hallConductanceQuantizedAt
    (framework : HallTransportFramework T)
    (conductance : T.Conductance) (electronNumber : Int)
    (chargeUnit : T.Transport) (regime : T.Regime) : Prop :=
  framework.validity.validAt framework.selectedDescription regime ∧
    0 < framework.planckConstantValue ∧
      0 < framework.transportValueAt chargeUnit ∧
        framework.conductanceValueAt conductance =
          framework.integerHallCoefficientValueAt electronNumber chargeUnit

theorem equation_eleven_flux_quantum_rewrites_current_coefficient
    (framework : HallTransportFramework T)
    (electronNumber : Int) (chargeUnit : T.Transport)
    (voltage : T.Voltage) (current : T.Current) (regime : T.Regime)
    (currentLaw :
      framework.integerTransferYieldsHallCurrentLawAt electronNumber
        chargeUnit voltage current regime) :
    framework.currentValueAt current =
      framework.integerHallCoefficientValueAt electronNumber chargeUnit *
        framework.voltageValueAt voltage := by
  rcases currentLaw with
    ⟨_, positivePlanck, positiveSpeed, positiveCharge, fluxQuantum, current⟩
  unfold OneFluxQuantumValueAt at fluxQuantum
  unfold integerHallCoefficientValueAt
  rw [current, fluxQuantum]
  field_simp [
    ne_of_gt positivePlanck,
    ne_of_gt positiveSpeed,
    ne_of_gt positiveCharge
  ]

theorem equation_eleven_current_law_uses_quantized_conductance_coefficient
    (framework : HallTransportFramework T)
    (electronNumber : Int) (chargeUnit : T.Transport)
    (voltage : T.Voltage) (current : T.Current)
    (conductance : T.Conductance) (regime : T.Regime)
    (currentLaw :
      framework.integerTransferYieldsHallCurrentLawAt electronNumber
        chargeUnit voltage current regime)
    (quantized :
      framework.hallConductanceQuantizedAt conductance electronNumber
        chargeUnit regime) :
    framework.currentValueAt current =
      framework.conductanceValueAt conductance *
        framework.voltageValueAt voltage := by
  rw [quantized.2.2.2]
  exact
    framework.equation_eleven_flux_quantum_rewrites_current_coefficient
      electronNumber chargeUnit voltage current regime currentLaw

def toAdiabaticCycleTransportContext
    (framework : HallTransportFramework T) :
    AdiabaticCycleTransportContext
      T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
        T.Transport T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.loopSystem
  selectedFamily := framework.fluxHamiltonianFamily
  selectedParameterSpace := framework.fluxParameterSpace
  selectedCycle := framework.oneFluxQuantumCycle
  selectedSector := framework.mobilityGapSector
  selectedTransportedAmount := framework.transferredCharge
  selectedTransportUnit := framework.electronChargeUnit
  selectedTransportIndex := framework.transferredElectronNumber
  selectedRegime := framework.bulkRegime
  validity := framework.validity
  familyDescribesSystemAt := framework.familyDescribesSystemAt
  familyDependsOnParametersAt := framework.familyDependsOnParametersAt
  cycleLiesInParameterSpaceAt := framework.cycleLiesInParameterSpaceAt
  cycleClosedUpToPhysicalEquivalenceAt :=
    framework.oneFluxQuantumReturnsFamilyByGaugeAt
  sectorSelectedAt := framework.sectorSelectedAt
  sectorIsolatedAlongCycleAt :=
    framework.mobilityGapIsolatesSectorAlongCycleAt
  cycleSlowEnoughAt := framework.fluxCycleSlowEnoughAt
  sectorAdiabaticallyFollowedAt := framework.sectorAdiabaticallyFollowedAt
  integratedTransportCalculatedAt :=
    framework.integratedChargeTransferCalculatedAt
  cycleIndexCalculatedAt := framework.integerElectronTransferCalculatedAt
  transportEqualsIndexUnitsAt := framework.chargeEqualsElectronUnitsAt

def sharedTransportModel
    (framework : HallTransportFramework T) :
    AdiabaticCycleTransportModel
      T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
        T.Transport T.Regime :=
  framework.toAdiabaticCycleTransportContext.selectedModel

theorem adiabatic_cycle_transport_model_retains_paper_semantics
    (framework : HallTransportFramework T) :
    framework.toAdiabaticCycleTransportContext
      |>.SelectedAdiabaticCycleTransportSemanticsAt
        framework.sharedTransportModel :=
  rfl

/-- Figure 1 and the dirty interacting bulk hypotheses. -/
def LoopMobilityGapSetup
    (framework : HallTransportFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.bulkRegime ∧
    framework.twoDimensionalRibbonBentIntoLoopAt
        framework.loopSystem framework.bulkRegime ∧
      framework.normalMagneticFieldThreadsRibbonAt
          framework.loopSystem framework.bulkRegime ∧
        framework.disorderBroadensLandauLevelsAt
            framework.loopSystem framework.bulkRegime ∧
          framework.extendedStatesSeparatedByLocalizedTailsAt
              framework.loopSystem framework.extendedSector
                framework.localizedSector framework.bulkRegime ∧
            framework.localFermiLevelEverywhereInMobilityGapAt
                framework.loopSystem framework.mobilityGapSector
                  framework.bulkRegime ∧
              framework.familyDescribesSystemAt
                  framework.fluxHamiltonianFamily framework.loopSystem
                    framework.bulkRegime ∧
                framework.familyDependsOnParametersAt
                    framework.fluxHamiltonianFamily
                      framework.fluxParameterSpace framework.bulkRegime ∧
                  framework.cycleLiesInParameterSpaceAt
                      framework.oneFluxQuantumCycle
                        framework.fluxParameterSpace framework.bulkRegime ∧
                    framework.oneFluxQuantumReturnsFamilyByGaugeAt
                        framework.fluxHamiltonianFamily
                          framework.oneFluxQuantumCycle framework.bulkRegime ∧
                      framework.sectorSelectedAt
                          framework.mobilityGapSector framework.loopSystem
                            framework.bulkRegime ∧
                        framework.mobilityGapIsolatesSectorAlongCycleAt
                            framework.mobilityGapSector
                              framework.fluxHamiltonianFamily
                                framework.oneFluxQuantumCycle
                                  framework.bulkRegime ∧
                          framework.fluxCycleSlowEnoughAt
                            framework.fluxHamiltonianFamily
                              framework.oneFluxQuantumCycle
                                framework.bulkRegime

theorem loop_mobility_gap_setup_realizes_shared_setup
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup) :
    framework.sharedTransportModel.SelectedSetup := by
  rcases setup with
    ⟨valid, _loop, _field, _disorder, _sectors, _fermi, familySystem,
      familyParameters, cycleParameters, gaugeReturn, selected, isolated,
      slow⟩
  exact
    ⟨valid, familySystem, familyParameters, cycleParameters, gaugeReturn,
      selected, isolated, slow⟩

/-- The many-body mobility gap blocks nonadiabatic quasiparticle excitation. -/
def MobilityGapAdiabaticFollowingCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.sharedTransportModel.SelectedSetup →
    framework.sectorAdiabaticallyFollowedAt
      framework.mobilityGapSector framework.fluxHamiltonianFamily
        framework.oneFluxQuantumCycle framework.bulkRegime

/-- Current integration identifies the charge moved through the cycle. -/
def FluxIntegratedChargeTransferCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.sharedTransportModel.SelectedSetup →
    framework.sectorAdiabaticallyFollowedAt
        framework.mobilityGapSector framework.fluxHamiltonianFamily
          framework.oneFluxQuantumCycle framework.bulkRegime →
      framework.integratedChargeTransferCalculatedAt
        framework.fluxHamiltonianFamily framework.mobilityGapSector
          framework.oneFluxQuantumCycle framework.transferredCharge
            framework.bulkRegime

/-- Gauge return restricts the bulk excitation to integer edge transfer. -/
def GaugeReturnIntegerTransferCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.sharedTransportModel.SelectedSetup →
    framework.sectorAdiabaticallyFollowedAt
        framework.mobilityGapSector framework.fluxHamiltonianFamily
          framework.oneFluxQuantumCycle framework.bulkRegime →
      framework.integerElectronTransferCalculatedAt
        framework.fluxHamiltonianFamily framework.mobilityGapSector
          framework.oneFluxQuantumCycle framework.transferredElectronNumber
            framework.bulkRegime

/-- The integer counts electron-charge units in the transferred charge. -/
def ChargeIndexCorrespondenceCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.integratedChargeTransferCalculatedAt
      framework.fluxHamiltonianFamily framework.mobilityGapSector
        framework.oneFluxQuantumCycle framework.transferredCharge
          framework.bulkRegime →
    framework.integerElectronTransferCalculatedAt
        framework.fluxHamiltonianFamily framework.mobilityGapSector
          framework.oneFluxQuantumCycle framework.transferredElectronNumber
            framework.bulkRegime →
      framework.chargeEqualsElectronUnitsAt
        framework.transferredCharge framework.electronChargeUnit
          framework.transferredElectronNumber framework.bulkRegime

theorem paper_inputs_make_shared_transport_route_applicable
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup)
    (following : framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : framework.FluxIntegratedChargeTransferCalculation)
    (index : framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : framework.ChargeIndexCorrespondenceCalculation) :
    framework.toAdiabaticCycleTransportContext.RouteApplicableAt
      framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext.inputs_make_route_applicable
    framework.adiabatic_cycle_transport_model_retains_paper_semantics
    (framework.loop_mobility_gap_setup_realizes_shared_setup setup)
    following transport index correspondence

theorem dirty_interacting_flux_cycle_establishes_quantized_charge_transfer
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup)
    (following : framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : framework.FluxIntegratedChargeTransferCalculation)
    (index : framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : framework.ChargeIndexCorrespondenceCalculation) :
    framework.toAdiabaticCycleTransportContext
      |>.EstablishedQuantizedAdiabaticCycleTransportAt
        framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext
    |>.applicable_route_establishes_quantized_transport
      (framework.paper_inputs_make_shared_transport_route_applicable
        setup following transport index correspondence)

/--
Original p. 5633 reaches the model-native stopping point for the dirty
interacting route: mobility-gap setup, adiabatic following, transferred
charge, integer electron count, charge-unit correspondence, and quantization
all hold together. The later Hall-conductance bridge remains paper-local.
-/
theorem dirty_interacting_flux_cycle_exhibits_nonvacuous_shared_quantized_transport
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup)
    (following : framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : framework.FluxIntegratedChargeTransferCalculation)
    (index : framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : framework.ChargeIndexCorrespondenceCalculation) :
    framework.sharedTransportModel
      |>.NonvacuousQuantizedAdiabaticCycleTransportAt :=
  framework.toAdiabaticCycleTransportContext
    |>.established_transport_exhibits_nonvacuous_quantized_adiabatic_cycle_transport
      (framework
        |>.dirty_interacting_flux_cycle_establishes_quantized_charge_transfer
          setup following transport index correspondence)

theorem established_flux_transport_realizes_every_shared_claim
    (framework : HallTransportFramework T)
    (established :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel) :
    ∀ claim,
      framework.toAdiabaticCycleTransportContext.ClaimHoldsAt
        framework.sharedTransportModel claim :=
  framework.toAdiabaticCycleTransportContext
    |>.established_transport_realizes_every_shared_claim established

def toAdiabaticCycleTransportInterpretation
    (framework : HallTransportFramework T) :
    AdiabaticCycleTransportInterpretation
      LaughlinTheory LaughlinWorld T.Description T.System T.Family
        T.ParameterSpace T.Cycle T.Sector T.Transport T.Regime where
  theoryUsesAdiabaticCycleTransportModel := framework.theoryUsesTransportModel
  adiabaticCycleTransportModelRepresentsWorld :=
    framework.transportModelRepresentsWorld
  theoryClaim := framework.theoryClaim
  physicalClaim := framework.physicalClaim

theorem laughlin_loop_inputs_realize_selected_adiabatic_cycle_transport_setup
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup) :
    framework.toAdiabaticCycleTransportContext
      |>.SelectedAdiabaticCycleTransportSetupAt
        framework.sharedTransportModel :=
  ⟨framework.adiabatic_cycle_transport_model_retains_paper_semantics,
    framework.loop_mobility_gap_setup_realizes_shared_setup setup⟩

theorem transport_model_inputs_establish_theory_model_grounding
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup)
    (theoryUse :
      framework.theoryUsesTransportModel
        .gaugeInvariantQuantumTransport framework.sharedTransportModel)
    (worldRepresentation :
      framework.transportModelRepresentsWorld
        framework.sharedTransportModel .selectedHallRibbon)
    (theoryTransfer :
      ∀ claim,
        framework.toAdiabaticCycleTransportContext.ClaimHoldsAt
            framework.sharedTransportModel claim →
          framework.theoryClaim .gaugeInvariantQuantumTransport
            framework.sharedTransportModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toAdiabaticCycleTransportContext.ClaimHoldsAt
            framework.sharedTransportModel claim →
          framework.physicalClaim .selectedHallRibbon
            framework.sharedTransportModel claim) :
    framework.toAdiabaticCycleTransportContext
      |>.TheoryModelGroundingAt
        framework.toAdiabaticCycleTransportInterpretation
        .gaugeInvariantQuantumTransport .selectedHallRibbon
        framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext
    |>.theory_model_inputs_establish_grounding
      framework.toAdiabaticCycleTransportInterpretation
      (framework
        |>.laughlin_loop_inputs_realize_selected_adiabatic_cycle_transport_setup
          setup)
      theoryUse worldRepresentation theoryTransfer worldTransfer

theorem paper_routes_establish_grounded_quantized_charge_transfer
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup)
    (following : framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : framework.FluxIntegratedChargeTransferCalculation)
    (index : framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : framework.ChargeIndexCorrespondenceCalculation)
    (grounding :
      framework.toAdiabaticCycleTransportContext
        |>.TheoryModelGroundingAt
          framework.toAdiabaticCycleTransportInterpretation
          .gaugeInvariantQuantumTransport .selectedHallRibbon
          framework.sharedTransportModel) :
    framework.toAdiabaticCycleTransportContext
      |>.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
        framework.toAdiabaticCycleTransportInterpretation
        .gaugeInvariantQuantumTransport .selectedHallRibbon
        framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext
    |>.established_and_grounding_establish_grounded_transport
      framework.toAdiabaticCycleTransportInterpretation
      (framework.dirty_interacting_flux_cycle_establishes_quantized_charge_transfer
        setup following transport index correspondence)
      grounding

theorem grounded_flux_transport_transfers_every_shared_claim
    (framework : HallTransportFramework T)
    (grounded :
      framework.toAdiabaticCycleTransportContext
        |>.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
          framework.toAdiabaticCycleTransportInterpretation
          .gaugeInvariantQuantumTransport .selectedHallRibbon
          framework.sharedTransportModel) :
    ∀ claim,
      (framework.toAdiabaticCycleTransportContext
        |>.toTheoryModelContext framework.toAdiabaticCycleTransportInterpretation
        |>.theoryEntails
          (AdiabaticCycleTransportContext.adiabaticCycleTransportTheoryAt
            LaughlinTheory.gaugeInvariantQuantumTransport
            framework.sharedTransportModel) claim ()) ∧
      (framework.toAdiabaticCycleTransportContext
        |>.toTheoryModelContext framework.toAdiabaticCycleTransportInterpretation
        |>.trueIn
          (AdiabaticCycleTransportContext.adiabaticCycleTransportWorldAt
            LaughlinWorld.selectedHallRibbon framework.sharedTransportModel)
          claim ()) :=
  framework.toAdiabaticCycleTransportContext
    |>.grounded_transport_transfers_all_claims_to_theory_and_world
      framework.toAdiabaticCycleTransportInterpretation grounded

/-- Equation (1) and the localized/extended phase-rigidity distinction. -/
def CurrentPhaseRigidityCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.LoopMobilityGapSetup →
    framework.currentIsAdiabaticFluxDerivativeOfEnergyAt
        framework.totalLoopCurrent framework.totalElectronicEnergy
          framework.fluxHamiltonianFamily framework.bulkRegime ∧
      framework.localizedSectorChangesOnlyByGaugePhaseAt
          framework.localizedSector framework.fluxHamiltonianFamily
            framework.bulkRegime ∧
        framework.localizedSectorCarriesNoLoopCurrentAt
            framework.localizedSector framework.totalLoopCurrent
              framework.bulkRegime ∧
          framework.extendedSectorHasLongRangePhaseCoherenceAt
            framework.extendedSector framework.loopSystem framework.bulkRegime

def EstablishedCurrentPhaseRigidity
    (framework : HallTransportFramework T) : Prop :=
  framework.currentIsAdiabaticFluxDerivativeOfEnergyAt
      framework.totalLoopCurrent framework.totalElectronicEnergy
        framework.fluxHamiltonianFamily framework.bulkRegime ∧
    framework.localizedSectorChangesOnlyByGaugePhaseAt
        framework.localizedSector framework.fluxHamiltonianFamily
          framework.bulkRegime ∧
      framework.localizedSectorCarriesNoLoopCurrentAt
          framework.localizedSector framework.totalLoopCurrent
            framework.bulkRegime ∧
        framework.extendedSectorHasLongRangePhaseCoherenceAt
          framework.extendedSector framework.loopSystem framework.bulkRegime

theorem loop_setup_establishes_current_phase_rigidity
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup)
    (calculation : framework.CurrentPhaseRigidityCalculation) :
    framework.EstablishedCurrentPhaseRigidity :=
  calculation setup

/-- Equations (3)-(11) in the clean noninteracting calculation. -/
def IdealFluxTransferCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.idealRegime →
    framework.idealEffectiveMassHamiltonianSelectedAt
        framework.fluxHamiltonianFamily framework.loopSystem
          framework.idealRegime →
      framework.SelectedIdealStateCenterEnergyFormulaAt →
      framework.landauGaugeCalculationShiftsStateCentersAt
          framework.fluxHamiltonianFamily framework.oneFluxQuantumCycle
            framework.idealRegime ∧
        framework.stateEnergyChangesLinearlyUnderFluxAt
            framework.totalElectronicEnergy framework.fluxHamiltonianFamily
              framework.oneFluxQuantumCycle framework.idealRegime ∧
          framework.oneFluxQuantumReturnsFamilyByGaugeAt
              framework.fluxHamiltonianFamily framework.oneFluxQuantumCycle
                framework.idealRegime ∧
            framework.idealFluxCycleTransfersIntegerElectronsAt
                framework.loopSystem framework.oneFluxQuantumCycle
                  framework.transferredElectronNumber framework.idealRegime ∧
              framework.integerTransferYieldsHallCurrentLawAt
                framework.transferredElectronNumber
                  framework.electronChargeUnit framework.edgePotentialDrop
                    framework.totalLoopCurrent framework.idealRegime ∧
                framework.hallConductanceQuantizedAt
                  framework.hallConductance
                    framework.transferredElectronNumber
                      framework.electronChargeUnit framework.idealRegime

/--
Raw source premises constituting Laughlin's argument across original pp.
5632-5633. The ideal flux calculation and dirty mobility-gap extension remain
distinct inputs even though both feed the shared integer-transport route.
-/
def LaughlinTransportDerivationObtains
    (framework : HallTransportFramework T) :
    LaughlinTransportDerivation → Prop
  | .fluxInsertionGaugeReturnAndMobilityGap =>
      framework.LoopMobilityGapSetup ∧
        framework.CurrentPhaseRigidityCalculation ∧
          framework.validity.validAt
              framework.selectedDescription framework.idealRegime ∧
            framework.idealEffectiveMassHamiltonianSelectedAt
                framework.fluxHamiltonianFamily framework.loopSystem
                  framework.idealRegime ∧
              framework.SelectedIdealStateCenterEnergyFormulaAt ∧
                framework.IdealFluxTransferCalculation ∧
                  framework.MobilityGapAdiabaticFollowingCalculation ∧
                    framework.FluxIntegratedChargeTransferCalculation ∧
                      framework.GaugeReturnIntegerTransferCalculation ∧
                        framework.ChargeIndexCorrespondenceCalculation

/--
The original flux-insertion derivation source-sensitively explains selected
integer-unit charge transport without consuming the completed transport
endpoint.
-/
theorem flux_insertion_source_inputs_realize_structural_adiabatic_cycle_transport
    (framework : HallTransportFramework T)
    (setup : framework.LoopMobilityGapSetup)
    (phaseRigidity : framework.CurrentPhaseRigidityCalculation)
    (idealValid : framework.validity.validAt
      framework.selectedDescription framework.idealRegime)
    (idealHamiltonian : framework.idealEffectiveMassHamiltonianSelectedAt
      framework.fluxHamiltonianFamily framework.loopSystem
        framework.idealRegime)
    (idealFormula : framework.SelectedIdealStateCenterEnergyFormulaAt)
    (idealCalculation : framework.IdealFluxTransferCalculation)
    (following : framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : framework.FluxIntegratedChargeTransferCalculation)
    (index : framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : framework.ChargeIndexCorrespondenceCalculation) :
    framework.sharedTransportModel
      |>.DirectSourceStructuralAdiabaticCycleTransportExplanationAt
        .fluxInsertionGaugeReturnAndMobilityGap
        framework.LaughlinTransportDerivationObtains := by
  have route :=
    framework.paper_inputs_make_shared_transport_route_applicable
      setup following transport index correspondence
  exact
    framework.sharedTransportModel
      |>.source_derivation_and_technical_route_realize_structural_adiabatic_cycle_transport
        LaughlinTransportDerivation.fluxInsertionGaugeReturnAndMobilityGap
        framework.LaughlinTransportDerivationObtains
        ⟨setup, phaseRigidity, idealValid, idealHamiltonian, idealFormula,
          idealCalculation, following, transport, index, correspondence⟩
        route.2

def EstablishedIdealFluxTransfer
    (framework : HallTransportFramework T) : Prop :=
  framework.SelectedIdealStateCenterEnergyFormulaAt ∧
    framework.landauGaugeCalculationShiftsStateCentersAt
        framework.fluxHamiltonianFamily framework.oneFluxQuantumCycle
          framework.idealRegime ∧
      framework.stateEnergyChangesLinearlyUnderFluxAt
          framework.totalElectronicEnergy framework.fluxHamiltonianFamily
            framework.oneFluxQuantumCycle framework.idealRegime ∧
        framework.oneFluxQuantumReturnsFamilyByGaugeAt
            framework.fluxHamiltonianFamily framework.oneFluxQuantumCycle
              framework.idealRegime ∧
          framework.idealFluxCycleTransfersIntegerElectronsAt
              framework.loopSystem framework.oneFluxQuantumCycle
                framework.transferredElectronNumber framework.idealRegime ∧
            framework.integerTransferYieldsHallCurrentLawAt
              framework.transferredElectronNumber framework.electronChargeUnit
                framework.edgePotentialDrop framework.totalLoopCurrent
                  framework.idealRegime ∧
              framework.hallConductanceQuantizedAt
                framework.hallConductance framework.transferredElectronNumber
                  framework.electronChargeUnit framework.idealRegime

theorem ideal_hamiltonian_and_flux_calculation_establish_equation_11
    (framework : HallTransportFramework T)
    (valid : framework.validity.validAt
      framework.selectedDescription framework.idealRegime)
    (hamiltonian : framework.idealEffectiveMassHamiltonianSelectedAt
      framework.fluxHamiltonianFamily framework.loopSystem
        framework.idealRegime)
    (formula : framework.SelectedIdealStateCenterEnergyFormulaAt)
    (calculation : framework.IdealFluxTransferCalculation) :
    framework.EstablishedIdealFluxTransfer :=
  ⟨formula, calculation valid hamiltonian formula⟩

/--
The property preserved in the dirty interacting extension is integer
quantization, not the particular integer obtained in the ideal calculation.
-/
def IntegerQuantizedHallResponseAt
    (framework : HallTransportFramework T)
    (conductance : T.Conductance) (regime : T.Regime) : Prop :=
  ∃ electronNumber,
    framework.hallConductanceQuantizedAt conductance electronNumber
      framework.electronChargeUnit regime

/--
Laughlin's ideal-to-dirty comparison as a neutral protected-prediction
context. Exact gauge return at both ends and the dirty-system mobility gap
supply paper-local protection; they do not identify the integer witness.
-/
def hallQuantizationProtectionContext
    (framework : HallTransportFramework T) :
    ProtectedPredictionContext T.Regime T.Conductance Unit where
  observableIn := fun conductance regime =>
    conductance = framework.hallConductance ∧
      framework.validity.validAt framework.selectedDescription regime
  predicts := fun regime conductance _ =>
    framework.IntegerQuantizedHallResponseAt conductance regime
  admissiblyConnected := fun source target =>
    source = framework.idealRegime ∧ target = framework.bulkRegime
  protectedAlong := fun conductance source target =>
    conductance = framework.hallConductance ∧
      source = framework.idealRegime ∧
        target = framework.bulkRegime ∧
          framework.oneFluxQuantumReturnsFamilyByGaugeAt
              framework.fluxHamiltonianFamily framework.oneFluxQuantumCycle
                source ∧
            framework.oneFluxQuantumReturnsFamilyByGaugeAt
                framework.fluxHamiltonianFamily framework.oneFluxQuantumCycle
                  target ∧
              framework.localFermiLevelEverywhereInMobilityGapAt
                  framework.loopSystem framework.mobilityGapSector target ∧
                framework.mobilityGapIsolatesSectorAlongCycleAt
                    framework.mobilityGapSector framework.fluxHamiltonianFamily
                      framework.oneFluxQuantumCycle target ∧
                  framework.fluxCycleSlowEnoughAt
                    framework.fluxHamiltonianFamily
                      framework.oneFluxQuantumCycle target

theorem ideal_result_realizes_protected_hall_source_calculation
    (framework : HallTransportFramework T)
    (valid : framework.validity.validAt
      framework.selectedDescription framework.idealRegime)
    (ideal : framework.EstablishedIdealFluxTransfer) :
    framework.hallQuantizationProtectionContext.CalculationAt
      framework.idealRegime framework.hallConductance () := by
  refine ⟨⟨rfl, valid⟩, ?_⟩
  exact ⟨framework.transferredElectronNumber, ideal.2.2.2.2.2.2⟩

/-- Transfer quantization plus the energy/current relation gives Eq. (11). -/
def QuantizedTransferToHallConductanceCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.toAdiabaticCycleTransportContext
      |>.EstablishedQuantizedAdiabaticCycleTransportAt
        framework.sharedTransportModel →
    framework.EstablishedCurrentPhaseRigidity →
      framework.integerTransferYieldsHallCurrentLawAt
          framework.transferredElectronNumber framework.electronChargeUnit
            framework.edgePotentialDrop framework.totalLoopCurrent
              framework.bulkRegime →
        framework.hallConductanceQuantizedAt
          framework.hallConductance framework.transferredElectronNumber
            framework.electronChargeUnit framework.bulkRegime

theorem dirty_interacting_quantized_transfer_yields_quantized_hall_conductance
    (framework : HallTransportFramework T)
    (transport :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel)
    (current : framework.EstablishedCurrentPhaseRigidity)
    (currentLaw : framework.integerTransferYieldsHallCurrentLawAt
      framework.transferredElectronNumber framework.electronChargeUnit
        framework.edgePotentialDrop framework.totalLoopCurrent
          framework.bulkRegime)
    (bridge : framework.QuantizedTransferToHallConductanceCalculation) :
    framework.hallConductanceQuantizedAt
      framework.hallConductance framework.transferredElectronNumber
        framework.electronChargeUnit framework.bulkRegime :=
  bridge transport current currentLaw

/--
The dirty interacting calculation supplies the substantive transfer bridge.
Its conclusion is existential in the integer, so the bridge preserves
quantization while allowing the dirty integer to differ from or equal zero
relative to the ideal integer.
-/
theorem dirty_interacting_calculations_realize_protected_hall_bridge
    (framework : HallTransportFramework T)
    (transport :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel)
    (current : framework.EstablishedCurrentPhaseRigidity)
    (currentLaw : framework.integerTransferYieldsHallCurrentLawAt
      framework.transferredElectronNumber framework.electronChargeUnit
        framework.edgePotentialDrop framework.totalLoopCurrent
          framework.bulkRegime)
    (conductanceCalculation :
      framework.QuantizedTransferToHallConductanceCalculation) :
    framework.hallQuantizationProtectionContext.ProtectedTransferBridge := by
  have targetQuantized :=
    framework.dirty_interacting_quantized_transfer_yields_quantized_hall_conductance
      transport current currentLaw conductanceCalculation
  intro source target conductance _value connected protection _sourcePrediction
  rcases connected with ⟨rfl, rfl⟩
  rcases protection with
    ⟨rfl, _source, _target, _idealGauge, _bulkGauge, _gap,
      _isolated, _slow⟩
  exact ⟨framework.transferredElectronNumber, targetQuantized⟩

theorem ideal_to_dirty_hall_quantization_transfers_as_property
    (framework : HallTransportFramework T)
    (idealValid : framework.validity.validAt
      framework.selectedDescription framework.idealRegime)
    (ideal : framework.EstablishedIdealFluxTransfer)
    (bulkSetup : framework.LoopMobilityGapSetup)
    (transport :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel)
    (current : framework.EstablishedCurrentPhaseRigidity)
    (currentLaw : framework.integerTransferYieldsHallCurrentLawAt
      framework.transferredElectronNumber framework.electronChargeUnit
        framework.edgePotentialDrop framework.totalLoopCurrent
          framework.bulkRegime)
    (conductanceCalculation :
      framework.QuantizedTransferToHallConductanceCalculation) :
    framework.hallQuantizationProtectionContext.EstablishedPredictionAt
      framework.idealRegime framework.bulkRegime
        framework.hallConductance () := by
  rcases bulkSetup with
    ⟨bulkValid, _loop, _field, _disorder, _sectors, bulkGap,
      _familySystem, _familyParameters, _cycleParameters, bulkGauge,
      _selected, isolated, slow⟩
  have idealGauge := ideal.2.2.2.1
  apply protected_transfer_route_establishes_target_prediction
  exact
    ⟨framework.ideal_result_realizes_protected_hall_source_calculation
        idealValid ideal,
      ⟨rfl, bulkValid⟩,
      ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, idealGauge, bulkGauge, bulkGap, isolated, slow⟩,
      framework.dirty_interacting_calculations_realize_protected_hall_bridge
        transport current currentLaw conductanceCalculation⟩

/--
Once the protected transfer bridge has been established, the ideal result and
bulk mobility-gap setup are the exact remaining inputs needed for the dirty
integer-quantization conclusion.
-/
theorem ideal_and_bulk_setups_with_protected_bridge_establish_quantized_conductance
    (framework : HallTransportFramework T)
    (idealValid : framework.validity.validAt
      framework.selectedDescription framework.idealRegime)
    (ideal : framework.EstablishedIdealFluxTransfer)
    (bulkSetup : framework.LoopMobilityGapSetup)
    (bridge : framework.hallQuantizationProtectionContext.ProtectedTransferBridge) :
    framework.IntegerQuantizedHallResponseAt
      framework.hallConductance framework.bulkRegime := by
  rcases bulkSetup with
    ⟨bulkValid, _loop, _field, _disorder, _sectors, bulkGap,
      _familySystem, _familyParameters, _cycleParameters, bulkGauge,
      _selected, isolated, slow⟩
  have established :=
    protected_transfer_route_establishes_target_prediction
      framework.hallQuantizationProtectionContext
      framework.idealRegime framework.bulkRegime framework.hallConductance ()
      ⟨framework.ideal_result_realizes_protected_hall_source_calculation
          idealValid ideal,
        ⟨rfl, bulkValid⟩,
        ⟨rfl, rfl⟩,
        ⟨rfl, rfl, rfl, ideal.2.2.2.1, bulkGauge, bulkGap, isolated, slow⟩,
        bridge⟩
  exact established.2

/-- Edge equilibration preserves, rather than independently proves, bulk law. -/
def EdgeEquilibrationCalculation
    (framework : HallTransportFramework T) : Prop :=
  framework.IntegerQuantizedHallResponseAt
      framework.hallConductance framework.bulkRegime →
    framework.edgeGapCollapsesAt framework.loopSystem framework.edgeRegime →
      framework.injectedParticlesThermalizeAtLocalFermiLevelAt
          framework.loopSystem framework.edgeRegime →
        framework.isothermalFluxDerivativeMatchesBulkAdiabaticDerivativeAt
            framework.loopSystem framework.fluxHamiltonianFamily
              framework.edgeRegime →
          framework.fluxInsertionPumpsBetweenEdgeFermiLevelsAt
              framework.loopSystem framework.oneFluxQuantumCycle
                framework.edgeRegime ∧
            framework.edgeEffectsPreserveBulkQuantizationAt
              framework.loopSystem framework.hallConductance
                framework.edgeRegime

def EstablishedEdgeAssessment
    (framework : HallTransportFramework T) : Prop :=
  framework.fluxInsertionPumpsBetweenEdgeFermiLevelsAt
      framework.loopSystem framework.oneFluxQuantumCycle
        framework.edgeRegime ∧
    framework.edgeEffectsPreserveBulkQuantizationAt
      framework.loopSystem framework.hallConductance framework.edgeRegime

theorem edge_thermodynamics_preserves_bulk_quantization
    (framework : HallTransportFramework T)
    (quantized : framework.IntegerQuantizedHallResponseAt
      framework.hallConductance framework.bulkRegime)
    (edgeGap : framework.edgeGapCollapsesAt
      framework.loopSystem framework.edgeRegime)
    (thermalization : framework.injectedParticlesThermalizeAtLocalFermiLevelAt
      framework.loopSystem framework.edgeRegime)
    (derivatives :
      framework.isothermalFluxDerivativeMatchesBulkAdiabaticDerivativeAt
        framework.loopSystem framework.fluxHamiltonianFamily
          framework.edgeRegime)
    (calculation : framework.EdgeEquilibrationCalculation) :
    framework.EstablishedEdgeAssessment :=
  calculation quantized edgeGap thermalization derivatives

/-- The final paragraph keeps calculations, open issues, and speculation apart. -/
def QualifiedErrorAssessment
    (framework : HallTransportFramework T) : Prop :=
  framework.possibleFluxDependenceUnresolvedAt
      framework.loopSystem framework.bulkRegime ∧
    framework.ringToStripSubstitutionUnresolvedAt
        framework.loopSystem framework.stripSystem framework.bulkRegime ∧
      framework.tunnelingEffectsUnresolvedAt
          framework.loopSystem framework.bulkRegime ∧
        framework.thermalActivationToMobilityEdgeProposedAt
            framework.loopSystem framework.finiteTemperatureRegime ∧
          framework.finiteNormalResistanceCalculatedAt
              framework.normalResistance framework.finiteTemperatureRegime ∧
            (framework.hallResistanceCorrectionCalculatedAt
                framework.normalResistance framework.hallResistanceCorrection
                  framework.finiteTemperatureRegime ∧
              framework.SelectedHallResistanceCorrectionFormulaAt) ∧
              framework.dominantThermalErrorClaimIsSpeculativeAt
                framework.loopSystem framework.finiteTemperatureRegime

theorem qualified_error_assessment_retains_printed_signed_resistance_law
    (framework : HallTransportFramework T)
    (assessment : framework.QualifiedErrorAssessment) :
    framework.selectedHallResistanceCorrectionFormulaReadout.EquationTwelveAt ∧
      framework.selectedHallResistanceCorrectionFormulaReadout.hallResistanceChangeValue =
        -(framework.selectedHallResistanceCorrectionFormulaReadout.idealHallResistanceValue ^ 3 /
          framework.selectedHallResistanceCorrectionFormulaReadout.normalResistancePerSquareValue ^ 2) := by
  rcases assessment with ⟨_, _, _, _, _, ⟨_, selected⟩, _⟩
  exact framework
    |>.selected_hall_correction_retains_equation_twelve_and_negative_deficit
      selected

def CompletePaperResult
    (framework : HallTransportFramework T) : Prop :=
  framework.EstablishedCurrentPhaseRigidity ∧
    framework.EstablishedIdealFluxTransfer ∧
      (framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel) ∧
        framework.IntegerQuantizedHallResponseAt
            framework.hallConductance framework.bulkRegime ∧
          framework.EstablishedEdgeAssessment ∧
            framework.QualifiedErrorAssessment

theorem independent_routes_establish_complete_laughlin_result
    (framework : HallTransportFramework T)
    (current : framework.EstablishedCurrentPhaseRigidity)
    (ideal : framework.EstablishedIdealFluxTransfer)
    (transport :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel)
    (conductance : framework.IntegerQuantizedHallResponseAt
      framework.hallConductance framework.bulkRegime)
    (edge : framework.EstablishedEdgeAssessment)
    (errors : framework.QualifiedErrorAssessment) :
    framework.CompletePaperResult :=
  ⟨current, ideal, transport, conductance, edge, errors⟩

namespace Countermodels

structure ReducedMobilityDensityGapReadout where
  extendedStateExcitationGapValue : Real
  extendedDensityOfStatesAtFermiValue : Real
  localizedDensityOfStatesAtFermiValue : Real

def ReducedMobilityDensityGapReadout.HasExtendedStateMobilityGap
    (readout : ReducedMobilityDensityGapReadout) : Prop :=
  0 < readout.extendedStateExcitationGapValue ∧
    readout.extendedDensityOfStatesAtFermiValue = 0 ∧
      0 < readout.localizedDensityOfStatesAtFermiValue

def ReducedMobilityDensityGapReadout.HasDensityOfStatesGap
    (readout : ReducedMobilityDensityGapReadout) : Prop :=
  readout.extendedDensityOfStatesAtFermiValue +
    readout.localizedDensityOfStatesAtFermiValue = 0

def mobilityGapWithLocalizedStatesAtFermi :
    ReducedMobilityDensityGapReadout where
  extendedStateExcitationGapValue := 1
  extendedDensityOfStatesAtFermiValue := 0
  localizedDensityOfStatesAtFermiValue := 2

theorem mobility_gap_does_not_require_a_density_of_states_gap :
    mobilityGapWithLocalizedStatesAtFermi.HasExtendedStateMobilityGap ∧
      ¬mobilityGapWithLocalizedStatesAtFermi.HasDensityOfStatesGap := by
  norm_num [ReducedMobilityDensityGapReadout.HasExtendedStateMobilityGap,
    ReducedMobilityDensityGapReadout.HasDensityOfStatesGap,
    mobilityGapWithLocalizedStatesAtFermi]

structure ReducedIdealDirtyTransferReadout where
  gaugeReturnResidualValue : Real
  idealTransferredElectronCount : Int
  dirtyTransferredElectronCount : Int

def ReducedIdealDirtyTransferReadout.HasGaugeReturnAndIdealTransfer
    (readout : ReducedIdealDirtyTransferReadout) : Prop :=
  readout.gaugeReturnResidualValue = 0 ∧
    0 < readout.idealTransferredElectronCount

def ReducedIdealDirtyTransferReadout.HasSameDirtyTransfer
    (readout : ReducedIdealDirtyTransferReadout) : Prop :=
  readout.dirtyTransferredElectronCount =
    readout.idealTransferredElectronCount

def ReducedIdealDirtyTransferReadout.HasAllowedDirtyIntegerTransfer
    (readout : ReducedIdealDirtyTransferReadout) : Prop :=
  readout.gaugeReturnResidualValue = 0 ∧
    0 ≤ readout.dirtyTransferredElectronCount

def ReducedIdealDirtyTransferReadout.HasNonzeroDirtyIntegerTransfer
    (readout : ReducedIdealDirtyTransferReadout) : Prop :=
  readout.dirtyTransferredElectronCount ≠ 0

def idealTwoElectronTransferWithZeroDirtyTransfer :
    ReducedIdealDirtyTransferReadout where
  gaugeReturnResidualValue := 0
  idealTransferredElectronCount := 2
  dirtyTransferredElectronCount := 0

theorem exact_gauge_return_does_not_preserve_the_ideal_hall_integer :
    idealTwoElectronTransferWithZeroDirtyTransfer.HasGaugeReturnAndIdealTransfer ∧
      ¬idealTwoElectronTransferWithZeroDirtyTransfer.HasSameDirtyTransfer := by
  norm_num [ReducedIdealDirtyTransferReadout.HasGaugeReturnAndIdealTransfer,
    ReducedIdealDirtyTransferReadout.HasSameDirtyTransfer,
    idealTwoElectronTransferWithZeroDirtyTransfer]

theorem allowed_dirty_integer_transfer_need_not_be_nonzero :
    idealTwoElectronTransferWithZeroDirtyTransfer.HasAllowedDirtyIntegerTransfer ∧
      ¬idealTwoElectronTransferWithZeroDirtyTransfer.HasNonzeroDirtyIntegerTransfer := by
  norm_num [ReducedIdealDirtyTransferReadout.HasAllowedDirtyIntegerTransfer,
    ReducedIdealDirtyTransferReadout.HasNonzeroDirtyIntegerTransfer,
    idealTwoElectronTransferWithZeroDirtyTransfer]

structure ReducedEdgeThermalizationReadout where
  edgeExcitationGapValue : Real
  edgeThermalizationRateValue : Real
  hallQuantizationErrorValue : Real

def ReducedEdgeThermalizationReadout.HasGapCollapseAndThermalization
    (readout : ReducedEdgeThermalizationReadout) : Prop :=
  readout.edgeExcitationGapValue = 0 ∧
    0 < readout.edgeThermalizationRateValue

def ReducedEdgeThermalizationReadout.HasEdgeInducedHallError
    (readout : ReducedEdgeThermalizationReadout) : Prop :=
  readout.hallQuantizationErrorValue ≠ 0

def thermalizedEdgeWithoutHallQuantizationError :
    ReducedEdgeThermalizationReadout where
  edgeExcitationGapValue := 0
  edgeThermalizationRateValue := 1
  hallQuantizationErrorValue := 0

theorem edge_thermalization_does_not_generate_a_hall_quantization_error :
    thermalizedEdgeWithoutHallQuantizationError.HasGapCollapseAndThermalization ∧
      ¬thermalizedEdgeWithoutHallQuantizationError.HasEdgeInducedHallError := by
  norm_num [ReducedEdgeThermalizationReadout.HasGapCollapseAndThermalization,
    ReducedEdgeThermalizationReadout.HasEdgeInducedHallError,
    thermalizedEdgeWithoutHallQuantizationError]

structure ReducedFiniteResistanceErrorScopeReadout where
  normalResistancePerSquareValue : Real
  hallResistanceDeficitValue : Real
  unresolvedTunnelingAmplitudeValue : Real

def ReducedFiniteResistanceErrorScopeReadout.HasFiniteResistanceAndHallDeficit
    (readout : ReducedFiniteResistanceErrorScopeReadout) : Prop :=
  0 < readout.normalResistancePerSquareValue ∧
    readout.hallResistanceDeficitValue < 0

def ReducedFiniteResistanceErrorScopeReadout.HasExcludedCompetingErrorSources
    (readout : ReducedFiniteResistanceErrorScopeReadout) : Prop :=
  readout.unresolvedTunnelingAmplitudeValue = 0

def finiteResistanceCorrectionWithUnresolvedTunneling :
    ReducedFiniteResistanceErrorScopeReadout where
  normalResistancePerSquareValue := 4
  hallResistanceDeficitValue := -(1 / 2)
  unresolvedTunnelingAmplitudeValue := 1

theorem finite_resistance_correction_does_not_establish_thermal_error_dominance :
    finiteResistanceCorrectionWithUnresolvedTunneling.HasFiniteResistanceAndHallDeficit ∧
      ¬finiteResistanceCorrectionWithUnresolvedTunneling.HasExcludedCompetingErrorSources := by
  norm_num [ReducedFiniteResistanceErrorScopeReadout.HasFiniteResistanceAndHallDeficit,
    ReducedFiniteResistanceErrorScopeReadout.HasExcludedCompetingErrorSources,
    finiteResistanceCorrectionWithUnresolvedTunneling]

theorem integer_label_does_not_supply_hall_conductance_formula :
    ∃ (electronNumber : Int) (charge planck conductance : Real),
      0 < charge ∧
        0 < planck ∧
          conductance ≠
            (electronNumber : Real) * charge ^ 2 / planck := by
  refine ⟨1, 1, 1, 0, by norm_num, by norm_num, ?_⟩
  intro equality
  norm_num at equality
  exact (by norm_num : (0 : Real) ≠ 1) equality

structure ReducedMobilityGapTransferReadout where
  mobilityGapValue : Real
  adiabaticFollowingResidual : Real
  transportedChargeNumerator : Nat
  transportedChargeDenominator : Nat

def ReducedMobilityGapTransferReadout.HasMobilityGapAndAdiabaticFollowing
    (readout : ReducedMobilityGapTransferReadout) : Prop :=
  0 < readout.mobilityGapValue ∧
    readout.adiabaticFollowingResidual = 0 ∧
      0 < readout.transportedChargeDenominator

def ReducedMobilityGapTransferReadout.HasIntegerChargeTransfer
    (readout : ReducedMobilityGapTransferReadout) : Prop :=
  readout.transportedChargeNumerator %
    readout.transportedChargeDenominator = 0

def mobilityGapFollowingWithHalfUnitTransfer :
    ReducedMobilityGapTransferReadout where
  mobilityGapValue := 1
  adiabaticFollowingResidual := 0
  transportedChargeNumerator := 1
  transportedChargeDenominator := 2

theorem mobility_gap_setup_and_following_do_not_supply_integer_transfer :
    mobilityGapFollowingWithHalfUnitTransfer.HasMobilityGapAndAdiabaticFollowing ∧
      ¬mobilityGapFollowingWithHalfUnitTransfer.HasIntegerChargeTransfer := by
  norm_num [
    ReducedMobilityGapTransferReadout.HasMobilityGapAndAdiabaticFollowing,
    ReducedMobilityGapTransferReadout.HasIntegerChargeTransfer,
    mobilityGapFollowingWithHalfUnitTransfer]

structure ReducedQuantizedHallTunnelingReadout where
  electronChargeValue : Real
  planckValue : Real
  hallIndexValue : Int
  hallConductanceValue : Real
  unresolvedTunnelingAmplitude : Real

def ReducedQuantizedHallTunnelingReadout.HasQuantizedHallConductance
    (readout : ReducedQuantizedHallTunnelingReadout) : Prop :=
  0 < readout.electronChargeValue ∧
    0 < readout.planckValue ∧
      readout.hallConductanceValue =
        (readout.hallIndexValue : Real) *
          readout.electronChargeValue ^ 2 / readout.planckValue

def ReducedQuantizedHallTunnelingReadout.HasClosedTunnelingScope
    (readout : ReducedQuantizedHallTunnelingReadout) : Prop :=
  readout.unresolvedTunnelingAmplitude = 0

def quantizedBulkWithUnresolvedTunneling :
    ReducedQuantizedHallTunnelingReadout where
  electronChargeValue := 1
  planckValue := 1
  hallIndexValue := 1
  hallConductanceValue := 1
  unresolvedTunnelingAmplitude := 1

theorem bulk_quantization_does_not_close_tunneling_scope :
    quantizedBulkWithUnresolvedTunneling.HasQuantizedHallConductance ∧
      ¬quantizedBulkWithUnresolvedTunneling.HasClosedTunnelingScope := by
  norm_num [
    ReducedQuantizedHallTunnelingReadout.HasQuantizedHallConductance,
    ReducedQuantizedHallTunnelingReadout.HasClosedTunnelingScope,
    quantizedBulkWithUnresolvedTunneling]

structure ReducedLocalizedCurrentHallReadout where
  localizedCurrentValue : Real
  electronChargeValue : Real
  planckValue : Real
  hallIndexValue : Int
  hallConductanceValue : Real

def ReducedLocalizedCurrentHallReadout.HasLocalizedZeroCurrent
    (readout : ReducedLocalizedCurrentHallReadout) : Prop :=
  0 < readout.electronChargeValue ∧
    0 < readout.planckValue ∧
      readout.hallIndexValue ≠ 0 ∧
        readout.localizedCurrentValue = 0

def ReducedLocalizedCurrentHallReadout.HasQuantizedHallConductance
    (readout : ReducedLocalizedCurrentHallReadout) : Prop :=
  readout.hallConductanceValue =
    (readout.hallIndexValue : Real) *
      readout.electronChargeValue ^ 2 / readout.planckValue

def localizedZeroCurrentWithoutHallQuantization :
    ReducedLocalizedCurrentHallReadout where
  localizedCurrentValue := 0
  electronChargeValue := 1
  planckValue := 1
  hallIndexValue := 1
  hallConductanceValue := 0

theorem localized_zero_current_does_not_establish_hall_quantization :
    localizedZeroCurrentWithoutHallQuantization.HasLocalizedZeroCurrent ∧
      ¬localizedZeroCurrentWithoutHallQuantization.HasQuantizedHallConductance := by
  norm_num [
    ReducedLocalizedCurrentHallReadout.HasLocalizedZeroCurrent,
    ReducedLocalizedCurrentHallReadout.HasQuantizedHallConductance,
    localizedZeroCurrentWithoutHallQuantization]

end Countermodels

end HallTransportFramework

end PhysicsLogic.Papers.LaughlinHall1981
