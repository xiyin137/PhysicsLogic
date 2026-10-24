import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.Idealization
import PhysicsLogic.Framework.SelfConsistentSpectralGap
import PhysicsLogic.Framework.TransverseMeissnerScreening
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Formal Logic of Bardeen-Cooper-Schrieffer 1957

This module parses the original paper *Theory of Superconductivity*. It keeps
the net-attraction criterion, paired variational ground state, quasiparticle
gap, qualified persistent-current argument, finite-temperature transition,
thermodynamic calculations, case-I/case-II coherence factors,
electromagnetic response, and approximation boundary as distinct logical
routes.

The many-body variational calculation, gap integrals, response kernels, and
numerical comparisons remain explicit proposition-valued hypotheses. Their
precise physical outputs are consumed by checked Lean deductions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BardeenCooperSchrieffer1957

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.Idealization

universe u

structure BCSTypes where
  System : Type u
  State : Type u
  PairConfiguration : Type u
  Momentum : Type u
  Interaction : Type u
  Hamiltonian : Type u
  Regime : Type u
  Gap : Type u
  Excitation : Type u
  Spectrum : Type u
  Temperature : Type u
  Process : Type u
  Response : Type u
  Current : Type u
  Field : Type u
  Kernel : Type u
  Dataset : Type u

/-- The paper-local theory role for the selected zero-temperature gap model. -/
inductive BCSGapTheory where
  | weakCouplingPairedState

/-- BCS's coherent variational pairing route to the selected spectral gap. -/
inductive BCSSelfConsistentSpectralGapDerivation where
  | coherentVariationalPairingGapAndPairBreakingSpectrum
deriving DecidableEq, Repr

/-- Theory role for the selected transverse electromagnetic response model. -/
inductive BCSMeissnerTheory where
  | weakCouplingElectrodynamics

/-- BCS's source route from the gapped paired state to transverse screening. -/
inductive BCSTransverseMeissnerScreeningDerivation where
  | coherenceFactorParamagneticDiamagneticLongWavelengthResponse
deriving DecidableEq, Repr

/-- The paper-local calculation connecting the BCS gap to Meissner response. -/
inductive BCSGapMeissnerHandoffDerivation where
  | variationalGapCaseIICoherenceLondonCurrentsAndFieldExpulsion
deriving DecidableEq, Repr

inductive BCSLimitingProperty where
  | nonzeroPairedGap
deriving DecidableEq

/-- The two signs distinguished in BCS equations (4.17)-(4.22). -/
inductive BCSCoherenceCase where
  | caseI
  | caseII
deriving DecidableEq

/--
Paper-local scalar readout for the long-wavelength current chain on Physical
Review pp. 1194-1195. The momentum integrals, angular integration, and
Pippard-kernel reconstruction remain imported calculations; this readout
retains the printed paramagnetic, diamagnetic, total-current, endpoint-ratio,
and gapless-cancellation formulas.
-/
structure LongWavelengthMeissnerFormulaReadout (T : BCSTypes) where
  response : T.Response
  inducedCurrent : T.Current
  paramagneticCurrent : T.Current
  diamagneticCurrent : T.Current
  vectorPotential : T.Field
  system : T.System
  selectedTemperature : T.Temperature
  zeroTemperature : T.Temperature
  criticalTemperature : T.Temperature
  numberDensityValue : Real
  electronChargeValue : Real
  electronMassValue : Real
  lightSpeedValue : Real
  gapMagnitudeValue : Real
  inverseTemperatureValue : Real
  gapAtInverseTemperature : Real -> Real
  zeroTemperatureLondonConstantValue : Real
  temperatureDependentLondonConstantValue : Real
  vectorPotentialComponentValue : Real
  paramagneticCurrentComponentValue : Real
  diamagneticCurrentComponentValue : Real
  totalCurrentComponentValue : Real
  zeroTemperatureLondonRatioValue : Real
  criticalTemperatureLondonRatioValue : Real
  gaplessLimitGapMagnitudeValue : Real
  gaplessParamagneticCurrentComponentValue : Real
  gaplessTotalCurrentComponentValue : Real
  wavevectorDirection : SpatialCurrentResponse.Wavevector
  vectorPotentialAmplitude : SpatialCurrentResponse.Amplitude
  paramagneticKernelAt : Real -> SpatialCurrentResponse.Kernel

namespace LongWavelengthMeissnerFormulaReadout

variable {T : BCSTypes}

open Filter Topology

noncomputable def gapDerivativeWithRespectToInverseTemperatureValue
    (readout : LongWavelengthMeissnerFormulaReadout T) : Real :=
  deriv readout.gapAtInverseTemperature readout.inverseTemperatureValue

noncomputable def diamagneticCoefficient
    (readout : LongWavelengthMeissnerFormulaReadout T) : Real :=
  readout.numberDensityValue * readout.electronChargeValue ^ 2 /
    (readout.electronMassValue * readout.lightSpeedValue)

noncomputable def londonStiffness
    (readout : LongWavelengthMeissnerFormulaReadout T) : Real :=
  (readout.zeroTemperatureLondonConstantValue /
    readout.temperatureDependentLondonConstantValue) *
      readout.diamagneticCoefficient

/-- The total current uses the same paramagnetic kernel and the diamagnetic
term (5.14). Its London limit is not an independently assigned response. -/
noncomputable def toSpatialResponseFamily
    (readout : LongWavelengthMeissnerFormulaReadout T) :
    SpatialCurrentResponse.RadialFamily where
  direction := readout.wavevectorDirection
  probe := readout.vectorPotentialAmplitude
  kernelAt := fun radius => readout.paramagneticKernelAt radius +
    SpatialCurrentResponse.scalarKernel (-readout.diamagneticCoefficient)

/-- BCS pp. 1192-1194: fixed transverse gauge, Lambda = m/(n e^2), and
the actual positive-wave-number limit of the paramagnetic current (5.22).
The momentum integral producing this limit remains a calculation input. -/
def SpatialTransverseParamagneticLimitAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  readout.wavevectorDirection ≠ 0 ∧ readout.vectorPotentialAmplitude ≠ 0 ∧
    SpatialCurrentResponse.Transverse readout.wavevectorDirection
      readout.vectorPotentialAmplitude ∧
    readout.vectorPotentialComponentValue =
      (readout.vectorPotentialAmplitude 0).re ∧
    readout.zeroTemperatureLondonConstantValue =
      readout.electronMassValue /
        (readout.numberDensityValue * readout.electronChargeValue ^ 2) ∧
    Tendsto (fun radius =>
        (readout.paramagneticKernelAt radius).mulVec readout.vectorPotentialAmplitude)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((readout.diamagneticCoefficient *
        (1 - readout.zeroTemperatureLondonConstantValue /
          readout.temperatureDependentLondonConstantValue) : Real) : Complex) •
            readout.vectorPotentialAmplitude))

/-- Positive physical scales needed for the printed quotients. The selected
probe component may vanish; nonzero probe response is a separate condition. -/
def FormulaDomainAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  0 < readout.numberDensityValue /\
    readout.electronChargeValue ≠ 0 /\
      0 < readout.electronMassValue /\
        0 < readout.lightSpeedValue /\
          0 < readout.gapMagnitudeValue /\
            0 < readout.inverseTemperatureValue /\
              0 < readout.zeroTemperatureLondonConstantValue /\
                0 < readout.temperatureDependentLondonConstantValue

/--
Physical Review p. 1194, equation (5.22): the long-wavelength paramagnetic
current retains the temperature-dependent London-ratio coefficient.
-/
def EquationFiveTwentyTwoParamagneticFormulaAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  readout.paramagneticCurrentComponentValue =
    (readout.numberDensityValue * readout.electronChargeValue ^ 2 /
        (readout.electronMassValue * readout.lightSpeedValue)) *
      (1 -
        readout.zeroTemperatureLondonConstantValue /
          readout.temperatureDependentLondonConstantValue) *
      readout.vectorPotentialComponentValue

/--
Physical Review p. 1194, equation (5.25): the finite-temperature London
constant is retained with the paper's derivative of the gap with respect to
inverse temperature. The gap and derivative refer to the same actual
function at the same finite inverse temperature.
-/
def EquationFiveTwentyFiveLondonConstantFormulaAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  DifferentiableAt Real readout.gapAtInverseTemperature readout.inverseTemperatureValue ∧
    readout.gapAtInverseTemperature readout.inverseTemperatureValue =
      readout.gapMagnitudeValue ∧
    readout.temperatureDependentLondonConstantValue =
      readout.zeroTemperatureLondonConstantValue *
        (1 +
          readout.inverseTemperatureValue / readout.gapMagnitudeValue *
            readout.gapDerivativeWithRespectToInverseTemperatureValue)

/--
Physical Review p. 1194, equation (5.26), together with the diamagnetic term
from equation (5.14): the total induced current is the sum of the selected
paramagnetic and diamagnetic components and equals the London-form opposing
current.
-/
def EquationFiveTwentySixTotalCurrentFormulaAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  readout.diamagneticCurrentComponentValue =
      -(readout.numberDensityValue * readout.electronChargeValue ^ 2 /
          (readout.electronMassValue * readout.lightSpeedValue)) *
        readout.vectorPotentialComponentValue /\
    readout.totalCurrentComponentValue =
        readout.paramagneticCurrentComponentValue +
          readout.diamagneticCurrentComponentValue /\
      readout.totalCurrentComponentValue =
          -(readout.zeroTemperatureLondonConstantValue /
              readout.temperatureDependentLondonConstantValue) *
            (readout.numberDensityValue * readout.electronChargeValue ^ 2 /
              (readout.electronMassValue * readout.lightSpeedValue)) *
            readout.vectorPotentialComponentValue /\
        readout.totalCurrentComponentValue =
          -(1 /
              (readout.temperatureDependentLondonConstantValue *
                readout.lightSpeedValue)) *
            readout.vectorPotentialComponentValue

/--
Physical Review p. 1194, equations (5.27a)-(5.27b): the selected London ratio
is one at zero temperature and vanishes at the critical-temperature limit.
-/
def EquationsFiveTwentySevenEndpointRatioFormulaAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  readout.zeroTemperatureLondonRatioValue = 1 /\
    readout.criticalTemperatureLondonRatioValue = 0

/--
Physical Review p. 1194, equations (5.28)-(5.29): in the gapless limit the
paramagnetic term cancels the diamagnetic one and the total current vanishes.
-/
def EquationsFiveTwentyEightAndTwentyNineGaplessFormulaAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  readout.gaplessLimitGapMagnitudeValue = 0 /\
    readout.gaplessParamagneticCurrentComponentValue =
        (readout.numberDensityValue * readout.electronChargeValue ^ 2 /
          (readout.electronMassValue * readout.lightSpeedValue)) *
          readout.vectorPotentialComponentValue /\
      readout.gaplessTotalCurrentComponentValue = 0

def SourceFormulaAt
    (readout : LongWavelengthMeissnerFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFiveTwentyTwoParamagneticFormulaAt /\
      readout.EquationFiveTwentyFiveLondonConstantFormulaAt /\
        readout.EquationFiveTwentySixTotalCurrentFormulaAt /\
          readout.EquationsFiveTwentySevenEndpointRatioFormulaAt /\
            readout.EquationsFiveTwentyEightAndTwentyNineGaplessFormulaAt /\
              readout.SpatialTransverseParamagneticLimitAt

theorem paramagnetic_limit_derives_actual_total_london_limit
    (readout : LongWavelengthMeissnerFormulaReadout T)
    (calculation : readout.SpatialTransverseParamagneticLimitAt) :
    readout.toSpatialResponseFamily.LondonLimitAt readout.londonStiffness := by
  have paramagnetic := calculation.2.2.2.2.2
  have diamagnetic : Tendsto
      (fun _ : Real =>
        (SpatialCurrentResponse.scalarKernel (-readout.diamagneticCoefficient)).mulVec
          readout.vectorPotentialAmplitude)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-readout.diamagneticCoefficient : Complex) •
        readout.vectorPotentialAmplitude)) := by
    simpa only [SpatialCurrentResponse.scalar_kernel_current, Complex.ofReal_neg]
      using (tendsto_const_nhds : Tendsto
        (fun _ : Real => (-readout.diamagneticCoefficient : Complex) •
          readout.vectorPotentialAmplitude)
        (nhdsWithin 0 (Set.Ioi 0)) _)
  have sum := paramagnetic.add diamagnetic
  have endpoint :
      (((readout.diamagneticCoefficient *
          (1 - readout.zeroTemperatureLondonConstantValue /
            readout.temperatureDependentLondonConstantValue) : Real) : Complex) •
        readout.vectorPotentialAmplitude) +
      (-readout.diamagneticCoefficient : Complex) • readout.vectorPotentialAmplitude =
      (-readout.londonStiffness : Complex) • readout.vectorPotentialAmplitude := by
    ext index
    change
      ((readout.diamagneticCoefficient *
          (1 - readout.zeroTemperatureLondonConstantValue /
            readout.temperatureDependentLondonConstantValue) : Real) : Complex) *
          readout.vectorPotentialAmplitude index +
        (-readout.diamagneticCoefficient : Complex) *
          readout.vectorPotentialAmplitude index =
      -(((readout.zeroTemperatureLondonConstantValue /
          readout.temperatureDependentLondonConstantValue) *
            readout.diamagneticCoefficient : Real) : Complex) *
          readout.vectorPotentialAmplitude index
    push_cast
    ring
  rw [endpoint] at sum
  change Tendsto (fun radius =>
      (readout.paramagneticKernelAt radius +
        SpatialCurrentResponse.scalarKernel (-readout.diamagneticCoefficient)).mulVec
          readout.vectorPotentialAmplitude)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((-readout.londonStiffness : Complex) • readout.vectorPotentialAmplitude))
  simpa only [Matrix.add_mulVec] using sum

theorem formula_domain_has_positive_london_stiffness
    (readout : LongWavelengthMeissnerFormulaReadout T)
    (domain : readout.FormulaDomainAt) : 0 < readout.londonStiffness := by
  rcases domain with ⟨density, charge, mass, speed, _gap, _temperature,
    zeroLondon, finiteLondon⟩
  exact mul_pos (div_pos zeroLondon finiteLondon)
    (div_pos (mul_pos density (sq_pos_of_ne_zero charge)) (mul_pos mass speed))

theorem spatial_calibration_retains_the_printed_london_coefficient
    (readout : LongWavelengthMeissnerFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (calibration : readout.SpatialTransverseParamagneticLimitAt) :
    readout.londonStiffness =
      1 / (readout.temperatureDependentLondonConstantValue * readout.lightSpeedValue) := by
  rcases domain with ⟨density, charge, mass, speed, _gap, _temperature,
    _zeroLondon, finiteLondon⟩
  dsimp [londonStiffness, diamagneticCoefficient]
  rw [calibration.2.2.2.2.1]
  field_simp

theorem source_formula_exhibits_actual_transverse_london_limit
    (readout : LongWavelengthMeissnerFormulaReadout T)
    (formula : readout.SourceFormulaAt) :
    readout.toSpatialResponseFamily.NonvacuousTransverseLondonLimitAt
      readout.londonStiffness := by
  have spatial := formula.2.2.2.2.2.2
  exact SpatialCurrentResponse.RadialFamily.transverse_setup_and_actual_limit_realize_london_response
    readout.toSpatialResponseFamily readout.londonStiffness spatial.1 spatial.2.1
    spatial.2.2.1 (readout.formula_domain_has_positive_london_stiffness formula.1)
    (readout.paramagnetic_limit_derives_actual_total_london_limit spatial)

theorem equation_five_twenty_six_opposes_nonzero_probe
    (readout : LongWavelengthMeissnerFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (formula : readout.EquationFiveTwentySixTotalCurrentFormulaAt)
    (nonzeroProbe : readout.vectorPotentialComponentValue ≠ 0) :
    readout.totalCurrentComponentValue *
        readout.vectorPotentialComponentValue < 0 := by
  have coefficientPositive :
      0 <
        1 /
          (readout.temperatureDependentLondonConstantValue *
            readout.lightSpeedValue) :=
    one_div_pos.mpr (mul_pos domain.2.2.2.2.2.2.2 domain.2.2.2.1)
  calc
    readout.totalCurrentComponentValue *
        readout.vectorPotentialComponentValue =
      -(1 /
          (readout.temperatureDependentLondonConstantValue *
            readout.lightSpeedValue)) *
        readout.vectorPotentialComponentValue ^ 2 := by
          rw [formula.2.2.2]
          ring
    _ < 0 := by
      nlinarith [sq_pos_of_ne_zero nonzeroProbe]

theorem equations_five_twenty_seven_keep_endpoint_ratios
    (readout : LongWavelengthMeissnerFormulaReadout T)
    (formula : readout.EquationsFiveTwentySevenEndpointRatioFormulaAt) :
    readout.zeroTemperatureLondonRatioValue = 1 /\
      readout.criticalTemperatureLondonRatioValue = 0 :=
  formula

theorem equations_five_twenty_eight_and_twenty_nine_cancel_gapless_current
    (readout : LongWavelengthMeissnerFormulaReadout T)
    (formula :
      readout.EquationsFiveTwentyEightAndTwentyNineGaplessFormulaAt) :
    readout.gaplessTotalCurrentComponentValue = 0 :=
  formula.2.2

namespace Countermodels

def longWavelengthFormulaTestTypes : BCSTypes where
  System := Unit
  State := Unit
  PairConfiguration := Unit
  Momentum := Unit
  Interaction := Unit
  Hamiltonian := Unit
  Regime := Unit
  Gap := Unit
  Excitation := Unit
  Spectrum := Unit
  Temperature := Unit
  Process := Unit
  Response := Unit
  Current := Unit
  Field := Unit
  Kernel := Unit
  Dataset := Unit

def wrongNamedLongWavelengthMeissnerFormulaReadout :
    LongWavelengthMeissnerFormulaReadout longWavelengthFormulaTestTypes where
  response := ()
  inducedCurrent := ()
  paramagneticCurrent := ()
  diamagneticCurrent := ()
  vectorPotential := ()
  system := ()
  selectedTemperature := ()
  zeroTemperature := ()
  criticalTemperature := ()
  numberDensityValue := 1
  electronChargeValue := 1
  electronMassValue := 1
  lightSpeedValue := 1
  gapMagnitudeValue := 1
  inverseTemperatureValue := 1
  gapAtInverseTemperature := fun _ => 1
  zeroTemperatureLondonConstantValue := 1
  temperatureDependentLondonConstantValue := 1
  vectorPotentialComponentValue := 1
  paramagneticCurrentComponentValue := 1
  diamagneticCurrentComponentValue := -1
  totalCurrentComponentValue := -1
  zeroTemperatureLondonRatioValue := 1
  criticalTemperatureLondonRatioValue := 0
  gaplessLimitGapMagnitudeValue := 0
  gaplessParamagneticCurrentComponentValue := 1
  gaplessTotalCurrentComponentValue := 0
  wavevectorDirection := ![0, 1, 0]
  vectorPotentialAmplitude := ![1, 0, 0]
  paramagneticKernelAt := fun _ => 0

def NamedLongWavelengthMeissnerOutputAt
    (readout :
      LongWavelengthMeissnerFormulaReadout longWavelengthFormulaTestTypes) :
    Prop :=
  readout.FormulaDomainAt ∧
    readout.vectorPotentialComponentValue ≠ 0 ∧
      readout.EquationsFiveTwentySevenEndpointRatioFormulaAt ∧
        readout.EquationsFiveTwentyEightAndTwentyNineGaplessFormulaAt

/-- Naming a Meissner response does not supply BCS's printed section-V
current formulas. -/
theorem named_long_wavelength_response_does_not_supply_printed_formulas :
    NamedLongWavelengthMeissnerOutputAt
        wrongNamedLongWavelengthMeissnerFormulaReadout /\
      Not wrongNamedLongWavelengthMeissnerFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedLongWavelengthMeissnerOutputAt,
      wrongNamedLongWavelengthMeissnerFormulaReadout,
      FormulaDomainAt, EquationsFiveTwentySevenEndpointRatioFormulaAt,
      EquationsFiveTwentyEightAndTwentyNineGaplessFormulaAt]
  · intro formulas
    have paramagnetic := formulas.2.1
    norm_num [wrongNamedLongWavelengthMeissnerFormulaReadout,
      EquationFiveTwentyTwoParamagneticFormulaAt] at paramagnetic

end Countermodels

end LongWavelengthMeissnerFormulaReadout

namespace Thermal

open Filter Set
open scoped Topology

noncomputable section

/-- One temperature family and one reduced free-energy functional. The numerical
coefficients have separate error budgets; no physical conclusion is a field. -/
structure Data where
  boltzmannConstant : Real
  densityOfStates : Real
  attractiveCoupling : Real
  phononCutoff : Real
  criticalTemperature : Real
  temperatureCeiling : Real
  magneticField : Real
  gap : Real -> Real
  freeEnergy : Real -> Real -> Real
  criticalCoefficient : Real
  criticalCoefficientError : Real
  criticalSlopeCoefficient : Real
  criticalSlopeCoefficientError : Real

namespace Data

def PhysicalDomainAt (data : Data) : Prop :=
  0 < data.boltzmannConstant ∧ 0 < data.densityOfStates ∧
    0 < data.attractiveCoupling ∧ 0 < data.phononCutoff ∧ 0 < data.criticalTemperature

def quasiparticleEnergy (normalEnergy gap : Real) : Real := Real.sqrt (normalEnergy ^ 2 + gap ^ 2)

def inverseTemperature (data : Data) (temperature : Real) : Real :=
  1 / (data.boltzmannConstant * temperature)

def gapIntegrand (data : Data) (temperature gap normalEnergy : Real) : Real :=
  Real.tanh (data.inverseTemperature temperature * quasiparticleEnergy normalEnergy gap / 2) /
    quasiparticleEnergy normalEnergy gap

def gapIntegral (data : Data) (temperature gap : Real) : Real :=
  ∫ normalEnergy in (0 : Real)..data.phononCutoff, data.gapIntegrand temperature gap normalEnergy

def fermiOccupation (data : Data) (temperature energy : Real) : Real :=
  1 / (Real.exp (data.inverseTemperature temperature * energy) + 1)

def coherenceProbability (normalEnergy gap : Real) : Real :=
  (1 - normalEnergy / quasiparticleEnergy normalEnergy gap) / 2

def excitationOccupation (data : Data) (temperature normalEnergy gap : Real) : Real :=
  data.fermiOccupation temperature (quasiparticleEnergy normalEnergy gap)

def electronOccupation (data : Data) (temperature normalEnergy gap : Real) : Real :=
  coherenceProbability normalEnergy gap + (1 - 2 * coherenceProbability normalEnergy gap) *
    data.excitationOccupation temperature normalEnergy gap

theorem the_fermi_occupations_of_opposite_energies_are_complementary
    (data : Data) (temperature energy : Real) :
    data.fermiOccupation temperature (-energy) = 1 - data.fermiOccupation temperature energy := by
  dsimp [fermiOccupation]
  rw [mul_neg, Real.exp_neg]
  have positive := Real.exp_pos (data.inverseTemperature temperature * energy)
  field_simp
  ring

theorem a_zero_gap_recovers_the_actual_normal_fermi_occupation
    (data : Data) (temperature energy : Real) :
    data.electronOccupation temperature energy 0 = data.fermiOccupation temperature energy := by
  rcases lt_trichotomy energy 0 with negative | zero | positive
  · have value : quasiparticleEnergy energy 0 = -energy := by
      simp [quasiparticleEnergy, Real.sqrt_sq_eq_abs, abs_of_neg negative]
    have ratio : energy / (-energy) = (-1 : Real) := by
      field_simp [ne_of_lt negative]
    simp only [electronOccupation, coherenceProbability, excitationOccupation, value, ratio]
    rw [data.the_fermi_occupations_of_opposite_energies_are_complementary]
    ring
  · subst energy
    norm_num [electronOccupation, coherenceProbability, excitationOccupation, quasiparticleEnergy, fermiOccupation]
    exact sub_self (1 : Real)
  · have value : quasiparticleEnergy energy 0 = energy := by
      simp [quasiparticleEnergy, Real.sqrt_sq_eq_abs, abs_of_pos positive]
    simp [electronOccupation, coherenceProbability, excitationOccupation, value, ne_of_gt positive]

/-- The anomalous pair amplitude after (3.19)-(3.25), with the same integral
that appears in the divided gap equation. -/
def pairAmplitude (data : Data) (temperature gap : Real) : Real :=
  data.densityOfStates * gap * data.gapIntegral temperature gap

def pairResponse (data : Data) (temperature gap : Real) : Real :=
  derivWithin (data.pairAmplitude temperature) (Ici 0) gap

def outsideShellIntegrand (data : Data) (temperature energy : Real) : Real :=
  Real.log (1 + Real.exp (-data.inverseTemperature temperature * energy))

def outsideShellFreeEnergy (data : Data) (temperature : Real) : Real :=
  -4 * data.densityOfStates * data.boltzmannConstant * temperature *
    ∫ energy in Ioi data.phononCutoff, data.outsideShellIntegrand temperature energy

def kineticIntegrand (data : Data) (temperature gap energy : Real) : Real :=
  energy * data.electronOccupation temperature energy gap

def entropyIntegrand (data : Data) (temperature gap energy : Real) : Real :=
  let occupation := data.excitationOccupation temperature energy gap
  occupation * Real.log occupation + (1 - occupation) * Real.log (1 - occupation)

/-- Equation (3.16) on the one-parameter coherence/occupation family. The
unpaired modes outside the interaction shell contribute only a normal term. -/
def sourceFreeEnergy (data : Data) (temperature gap : Real) : Real :=
  data.outsideShellFreeEnergy temperature +
    4 * data.densityOfStates *
      (∫ energy in (0 : Real)..data.phononCutoff, data.kineticIntegrand temperature gap energy) -
    data.attractiveCoupling * data.pairAmplitude temperature gap ^ 2 +
    4 * data.densityOfStates * data.boltzmannConstant * temperature *
      ∫ energy in (0 : Real)..data.phononCutoff, data.entropyIntegrand temperature gap energy

def SourceFreeEnergyFunctionalAt (data : Data) (temperature : Real) : Prop :=
  MeasureTheory.IntegrableOn (data.outsideShellIntegrand temperature) (Ioi data.phononCutoff) ∧
    ∀ gap, 0 <= gap ->
      IntervalIntegrable (data.kineticIntegrand temperature gap) MeasureTheory.volume 0 data.phononCutoff ∧
      IntervalIntegrable (data.entropyIntegrand temperature gap) MeasureTheory.volume 0 data.phononCutoff ∧
      data.freeEnergy temperature gap = data.sourceFreeEnergy temperature gap

def PairResponsePositiveAt (data : Data) (temperature : Real) : Prop :=
  ∀ gap, 0 <= gap -> 0 < data.pairResponse temperature gap

def inversePairingStrength (data : Data) : Real :=
  1 / (data.densityOfStates * data.attractiveCoupling)

/-- Equation (3.27) has already divided by the nonzero gap. -/
def DividedGapEquationAt (data : Data) (temperature gap : Real) : Prop :=
  data.gapIntegral temperature gap = data.inversePairingStrength

def UndividedGapEquationAt (data : Data) (temperature gap : Real) : Prop :=
  gap * (data.inversePairingStrength - data.gapIntegral temperature gap) = 0

def FreeEnergyMinimumAt (data : Data) (temperature gap : Real) : Prop :=
  0 <= gap ∧ ∀ trial, 0 <= trial -> data.freeEnergy temperature gap <= data.freeEnergy temperature trial

/-- Along the source variational family the derivative is
2 (gap - V pairAmplitude) pairResponse. It is not the off-shell derivative
of an auxiliary mean-field gap potential with pairResponse omitted. -/
def FreeEnergyGradientAt (data : Data) (temperature : Real) : Prop :=
  ∀ gap, 0 <= gap -> HasDerivWithinAt (data.freeEnergy temperature)
    (2 * data.densityOfStates * data.attractiveCoupling * gap * data.pairResponse temperature gap *
      (data.inversePairingStrength - data.gapIntegral temperature gap))
      (Ici 0) gap

theorem a_nonzero_gap_allows_division_of_the_actual_gap_equation
    (data : Data) (temperature gap : Real) (nonzero : gap ≠ 0)
    (equation : data.UndividedGapEquationAt temperature gap) :
    data.DividedGapEquationAt temperature gap := by
  have residual := (mul_eq_zero.mp equation).resolve_left nonzero
  exact (sub_eq_zero.mp residual).symm

theorem the_normal_branch_solves_the_undivided_equation (data : Data) (temperature : Real) :
    data.UndividedGapEquationAt temperature 0 := by simp [UndividedGapEquationAt]

theorem the_normal_branch_is_stationary_for_the_actual_free_energy
    (data : Data) (temperature : Real) (gradient : data.FreeEnergyGradientAt temperature) :
    HasDerivWithinAt (data.freeEnergy temperature) 0 (Ici 0) 0 := by
  simpa using gradient 0 le_rfl

theorem a_positive_solution_and_the_kernel_order_select_the_equilibrium_minimum
    (data : Data) (temperature gap : Real) (density : 0 < data.densityOfStates)
    (coupling : 0 < data.attractiveCoupling) (response : data.PairResponsePositiveAt temperature)
    (positive : 0 < gap) (equation : data.DividedGapEquationAt temperature gap)
    (kernel : StrictAntiOn (data.gapIntegral temperature) (Ici 0))
    (gradient : data.FreeEnergyGradientAt temperature) :
    data.FreeEnergyMinimumAt temperature gap ∧
      data.freeEnergy temperature gap < data.freeEnergy temperature 0 := by
  have continuous : ContinuousOn (data.freeEnergy temperature) (Ici 0) :=
    fun value member => (gradient value member).continuousWithinAt
  have below : StrictAntiOn (data.freeEnergy temperature) (Icc 0 gap) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous.mono (fun _ h => h.1))
    intro trial inside
    simp only [interior_Icc, mem_Ioo] at inside
    rw [(gradient trial inside.1.le).hasDerivAt (Ici_mem_nhds inside.1) |>.deriv]
    have ordered := kernel inside.1.le positive.le inside.2
    change data.gapIntegral temperature gap = data.inversePairingStrength at equation
    rw [equation] at ordered
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) density) coupling) inside.1) (response trial inside.1.le))
      (sub_neg.mpr ordered)
  have above : StrictMonoOn (data.freeEnergy temperature) (Ici gap) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous.mono (fun _ h => positive.le.trans h))
    intro trial inside
    simp only [interior_Ici, mem_Ioi] at inside
    have trialPositive := positive.trans inside
    rw [(gradient trial trialPositive.le).hasDerivAt (Ici_mem_nhds trialPositive) |>.deriv]
    have ordered := kernel positive.le trialPositive.le inside
    change data.gapIntegral temperature gap = data.inversePairingStrength at equation
    rw [equation] at ordered
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) density) coupling) trialPositive) (response trial trialPositive.le))
      (sub_pos.mpr ordered)
  refine ⟨⟨positive.le, ?_⟩, below ⟨le_rfl, positive.le⟩ ⟨positive.le, le_rfl⟩ positive⟩
  intro trial nonnegative
  rcases lt_trichotomy trial gap with less | equal | greater
  · exact (below ⟨nonnegative, less.le⟩ ⟨positive.le, le_rfl⟩ less).le
  · simp [equal]
  · exact (above (by change gap <= gap; exact le_rfl) greater.le greater).le

theorem a_subcritical_normal_stationary_point_is_not_the_equilibrium_state
    (data : Data) (temperature gap : Real) (density : 0 < data.densityOfStates)
    (coupling : 0 < data.attractiveCoupling) (response : data.PairResponsePositiveAt temperature)
    (positive : 0 < gap) (equation : data.DividedGapEquationAt temperature gap)
    (kernel : StrictAntiOn (data.gapIntegral temperature) (Ici 0))
    (gradient : data.FreeEnergyGradientAt temperature) :
    HasDerivWithinAt (data.freeEnergy temperature) 0 (Ici 0) 0 ∧
      ¬data.FreeEnergyMinimumAt temperature 0 ∧ ¬data.DividedGapEquationAt temperature 0 := by
  have selected := data.a_positive_solution_and_the_kernel_order_select_the_equilibrium_minimum
    temperature gap density coupling response positive equation kernel gradient
  refine ⟨data.the_normal_branch_is_stationary_for_the_actual_free_energy temperature gradient, ?_, ?_⟩
  · intro minimum
    exact (not_le_of_gt selected.2) (minimum.2 gap positive.le)
  · intro normal
    have ordered := kernel (show (0 : Real) ∈ Ici 0 from le_refl (0 : Real)) positive.le positive
    change data.gapIntegral temperature gap = data.inversePairingStrength at equation
    change data.gapIntegral temperature 0 = data.inversePairingStrength at normal
    rw [normal, equation] at ordered
    exact lt_irrefl _ ordered

theorem the_critical_kernel_bound_excludes_every_positive_gap
    (data : Data) (temperature : Real)
    (kernel : StrictAntiOn (data.gapIntegral temperature) (Ici 0))
    (normalBound : data.gapIntegral temperature 0 <= data.inversePairingStrength) :
    ∀ gap, 0 < gap -> ¬data.DividedGapEquationAt temperature gap := by
  intro gap positive equation
  have ordered := kernel (show (0 : Real) ∈ Ici 0 from le_refl (0 : Real)) positive.le positive
  change data.gapIntegral temperature gap = data.inversePairingStrength at equation
  rw [equation] at ordered
  exact (not_lt_of_ge normalBound) ordered

theorem no_positive_solution_forces_a_nonnegative_selected_solution_to_zero
    (data : Data) (temperature gap : Real) (nonnegative : 0 <= gap)
    (equation : data.UndividedGapEquationAt temperature gap)
    (noPositive : ∀ candidate, 0 < candidate -> ¬data.DividedGapEquationAt temperature candidate) :
    gap = 0 := by
  by_contra nonzero
  exact noPositive gap (lt_of_le_of_ne nonnegative (Ne.symm nonzero))
    (data.a_nonzero_gap_allows_division_of_the_actual_gap_equation temperature gap nonzero equation)

theorem the_critical_kernel_bound_selects_the_normal_free_energy_minimum
    (data : Data) (temperature : Real) (density : 0 < data.densityOfStates)
    (coupling : 0 < data.attractiveCoupling) (response : data.PairResponsePositiveAt temperature)
    (kernel : StrictAntiOn (data.gapIntegral temperature) (Ici 0))
    (normalBound : data.gapIntegral temperature 0 <= data.inversePairingStrength)
    (gradient : data.FreeEnergyGradientAt temperature) :
    data.FreeEnergyMinimumAt temperature 0 := by
  have increasing : StrictMonoOn (data.freeEnergy temperature) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun value member => (gradient value member).continuousWithinAt)
    intro trial inside
    simp only [interior_Ici, mem_Ioi] at inside
    rw [(gradient trial inside.le).hasDerivAt (Ici_mem_nhds inside) |>.deriv]
    have ordered := (kernel (le_refl (0 : Real)) inside.le inside).trans_le normalBound
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) density) coupling) inside) (response trial inside.le))
      (sub_pos.mpr ordered)
  refine ⟨le_rfl, ?_⟩
  intro trial nonnegative
  rcases eq_or_lt_of_le nonnegative with equal | positive
  · simp [← equal]
  · exact (increasing (le_refl (0 : Real)) nonnegative positive).le

theorem a_gap_family_minimum_bounds_every_admissible_variational_state
    {State : Type*} (data : Data) (temperature gap : Real)
    (energy : State -> Real) (admissible : State -> Prop) (candidate : State)
    (prepared : admissible candidate) (represented : energy candidate = data.freeEnergy temperature gap)
    (reduction : ∀ state, admissible state ->
      ∃ trial, 0 <= trial ∧ data.freeEnergy temperature trial <= energy state)
    (minimum : data.FreeEnergyMinimumAt temperature gap) :
    admissible candidate ∧ ∀ state, admissible state -> energy candidate <= energy state := by
  refine ⟨prepared, ?_⟩
  intro state allowed
  obtain ⟨trial, physical, lower⟩ := reduction state allowed
  rw [represented]
  exact (minimum.2 trial physical).trans lower

def criticalApproach (data : Data) : Filter Real := nhdsWithin data.criticalTemperature (Iio data.criticalTemperature)

def criticalScale (data : Data) (temperature : Real) : Real :=
  data.boltzmannConstant * data.criticalTemperature * Real.sqrt (1 - temperature / data.criticalTemperature)

def HasSquareRootLeadingProfile (data : Data) : Prop :=
  0 < data.criticalCoefficient ∧
    Tendsto (fun temperature => data.gap temperature / data.criticalScale temperature)
      data.criticalApproach (𝓝 data.criticalCoefficient)

def PrintedGapCoefficientControlledAt (data : Data) : Prop :=
  0 <= data.criticalCoefficientError ∧ |data.criticalCoefficient - 16 / 5| <= data.criticalCoefficientError

def printedGapPrediction (data : Data) (temperature : Real) : Real :=
  (16 / 5 : Real) * data.criticalScale temperature

theorem the_critical_approach_is_nontrivial (data : Data) : data.criticalApproach.NeBot := by
  dsimp [criticalApproach]
  infer_instance

theorem the_critical_scale_actually_tends_to_zero
    (data : Data) (critical : data.criticalTemperature ≠ 0) :
    Tendsto data.criticalScale data.criticalApproach (𝓝 0) := by
  have temperature : Tendsto (fun value : Real => value) data.criticalApproach (𝓝 data.criticalTemperature) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have reduced : Tendsto (fun value => 1 - value / data.criticalTemperature) data.criticalApproach (𝓝 0) := by
    simpa [critical] using (temperature.div_const data.criticalTemperature).const_sub 1
  simpa [criticalScale] using reduced.sqrt.const_mul (data.boltzmannConstant * data.criticalTemperature)

theorem a_square_root_leading_profile_derives_actual_gap_closure
    (data : Data) (boltzmann : 0 < data.boltzmannConstant)
    (critical : 0 < data.criticalTemperature) (profile : data.HasSquareRootLeadingProfile) :
    Tendsto data.gap data.criticalApproach (𝓝 0) := by
  have below : ∀ᶠ temperature in data.criticalApproach, temperature < data.criticalTemperature :=
    self_mem_nhdsWithin
  have identity : (fun temperature => (data.gap temperature / data.criticalScale temperature) *
      data.criticalScale temperature) =ᶠ[data.criticalApproach] data.gap := by
    filter_upwards [below] with temperature small
    have reduced : 0 < 1 - temperature / data.criticalTemperature := by
      have ratio := (div_lt_one critical).mpr small
      linarith
    have scalePositive : 0 < data.criticalScale temperature :=
      mul_pos (mul_pos boltzmann critical) (Real.sqrt_pos.mpr reduced)
    exact div_mul_cancel₀ _ scalePositive.ne'
  simpa using (profile.2.mul (data.the_critical_scale_actually_tends_to_zero critical.ne')).congr' identity

theorem the_printed_leading_law_has_an_explicit_eventual_error_budget
    (data : Data) (boltzmann : 0 < data.boltzmannConstant)
    (critical : 0 < data.criticalTemperature) (profile : data.HasSquareRootLeadingProfile)
    (coefficient : data.PrintedGapCoefficientControlledAt) (remainder : Real) (positive : 0 < remainder) :
    ∀ᶠ temperature in data.criticalApproach, 0 < temperature ∧ temperature < data.criticalTemperature ∧
      |data.gap temperature - data.printedGapPrediction temperature| <=
        (data.criticalCoefficientError + remainder) * data.criticalScale temperature := by
  have aboveZero : ∀ᶠ temperature in data.criticalApproach, 0 < temperature :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds critical)
  have below : ∀ᶠ temperature in data.criticalApproach, temperature < data.criticalTemperature :=
    self_mem_nhdsWithin
  have small := (Metric.tendsto_nhds.mp profile.2) remainder positive
  filter_upwards [aboveZero, below, small] with temperature physical near error
  refine ⟨physical, near, ?_⟩
  have reduced : 0 < 1 - temperature / data.criticalTemperature := by
    have ratio := (div_lt_one critical).mpr near
    linarith
  have scalePositive : 0 < data.criticalScale temperature :=
    mul_pos (mul_pos boltzmann critical) (Real.sqrt_pos.mpr reduced)
  have normalized : |data.gap temperature / data.criticalScale temperature - (16 / 5 : Real)| <=
      data.criticalCoefficientError + remainder := by
    have triangle := abs_sub_le (data.gap temperature / data.criticalScale temperature)
      data.criticalCoefficient (16 / 5)
    rw [Real.dist_eq] at error
    linarith [coefficient.2]
  have factor : data.gap temperature - data.printedGapPrediction temperature =
      (data.gap temperature / data.criticalScale temperature - (16 / 5 : Real)) * data.criticalScale temperature := by
    dsimp [printedGapPrediction]
    field_simp
  rw [factor, abs_mul, abs_of_pos scalePositive]
  exact mul_le_mul_of_nonneg_right normalized scalePositive.le

def normalFreeEnergy (data : Data) (temperature : Real) : Real := data.freeEnergy temperature 0
def pairedFreeEnergy (data : Data) (temperature : Real) : Real :=
  data.freeEnergy temperature (data.gap temperature)
def partialEntropy (data : Data) (temperature gap : Real) : Real :=
  -deriv (fun value => data.freeEnergy value gap) temperature
def normalEntropy (data : Data) (temperature : Real) : Real := -deriv data.normalFreeEnergy temperature
def pairedEntropy (data : Data) (temperature : Real) : Real := -deriv data.pairedFreeEnergy temperature
def normalHeat (data : Data) (temperature : Real) : Real := temperature * deriv data.normalEntropy temperature
def pairedHeat (data : Data) (temperature : Real) : Real := temperature * deriv data.pairedEntropy temperature
def heatDifference (data : Data) (temperature : Real) : Real := data.pairedHeat temperature - data.normalHeat temperature

/-- The envelope identity and derivative regularity are explicit analytic
outputs of the variational free-energy calculation, not transition labels. -/
def ThermodynamicRegularityAt (data : Data) : Prop :=
  ContinuousAt (fun point : Real × Real => data.freeEnergy point.1 point.2) (data.criticalTemperature, 0) ∧
    ContinuousAt (fun point : Real × Real => data.partialEntropy point.1 point.2) (data.criticalTemperature, 0) ∧
    ContinuousAt data.normalHeat data.criticalTemperature ∧
    ∀ temperature, 0 < temperature -> temperature < data.temperatureCeiling ->
      (∀ gap, 0 <= gap -> DifferentiableAt Real (fun value => data.freeEnergy value gap) temperature) ∧
      DifferentiableAt Real data.normalEntropy temperature ∧
      (temperature < data.criticalTemperature ->
        HasDerivAt data.pairedFreeEnergy
          (deriv (fun value => data.freeEnergy value (data.gap temperature)) temperature) temperature ∧
        DifferentiableAt Real data.pairedEntropy temperature)

def criticalInverseTemperature (data : Data) : Real := data.inverseTemperature data.criticalTemperature
def gapAtInverseTemperature (data : Data) (inverse : Real) : Real :=
  data.gap (1 / (data.boltzmannConstant * inverse))
def squaredGapSlope (data : Data) : Real :=
  derivWithin (fun inverse => data.gapAtInverseTemperature inverse ^ 2)
    (Ici data.criticalInverseTemperature) data.criticalInverseTemperature

def CriticalGapSlopeAt (data : Data) : Prop :=
  0 < data.criticalSlopeCoefficient ∧
    HasDerivWithinAt (fun inverse => data.gapAtInverseTemperature inverse ^ 2)
      (data.criticalSlopeCoefficient / data.criticalInverseTemperature ^ 3)
        (Ici data.criticalInverseTemperature) data.criticalInverseTemperature

def PrintedSlopeCoefficientControlledAt (data : Data) : Prop :=
  0 <= data.criticalSlopeCoefficientError ∧
    |data.criticalSlopeCoefficient - 51 / 5| <= data.criticalSlopeCoefficientError

/-- Equation (3.47) after extending the thermal energy integral to infinity. -/
def leadingCriticalHeatJump (data : Data) : Real :=
  data.boltzmannConstant * data.densityOfStates * data.criticalInverseTemperature ^ 2 * data.squaredGapSlope

/-- The source's finite phonon shell retains this factor before the weak-coupling
extension of the thermal integral to infinity. -/
def criticalThermalShellFactor (data : Data) : Real :=
  Real.tanh (data.criticalInverseTemperature * data.phononCutoff / 2)

def criticalHeatJump (data : Data) : Real :=
  data.leadingCriticalHeatJump * data.criticalThermalShellFactor

/-- The one-sided heat calculation with the finite interaction shell retained.
Its difference from the printed infinite-limit expression is not set to zero. -/
def HeatCalculationAt (data : Data) : Prop :=
  Tendsto data.heatDifference data.criticalApproach (𝓝 data.criticalHeatJump)

theorem the_finite_thermal_shell_factor_is_positive_and_strictly_below_one
    (data : Data) (domain : data.PhysicalDomainAt) :
    0 < data.criticalThermalShellFactor ∧ data.criticalThermalShellFactor < 1 := by
  have inversePositive : 0 < data.criticalInverseTemperature :=
    one_div_pos.mpr (mul_pos domain.1 domain.2.2.2.2)
  have argument : 0 < data.criticalInverseTemperature * data.phononCutoff / 2 :=
    div_pos (mul_pos inversePositive domain.2.2.2.1) (by norm_num)
  refine ⟨?_, Real.tanh_lt_one _⟩
  rw [criticalThermalShellFactor, Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem the_thermal_shell_tail_has_an_actual_exponential_bound
    (data : Data) (domain : data.PhysicalDomainAt) :
    0 < 1 - data.criticalThermalShellFactor ∧
      1 - data.criticalThermalShellFactor <=
        2 * Real.exp (-data.criticalInverseTemperature * data.phononCutoff) := by
  have factor := data.the_finite_thermal_shell_factor_is_positive_and_strictly_below_one domain
  refine ⟨sub_pos.mpr factor.2, ?_⟩
  let x := data.criticalInverseTemperature * data.phononCutoff / 2
  have e := Real.exp_pos x
  have tail : 1 - Real.tanh x = 2 / (Real.exp x ^ 2 + 1) := by
    rw [Real.tanh_eq, Real.exp_neg]
    field_simp
    ring
  have denominator : 0 < Real.exp x ^ 2 + 1 := by positivity
  have estimate : 2 / (Real.exp x ^ 2 + 1) <= 2 / Real.exp x ^ 2 := by
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos e) (by linarith)
  have exponent : -data.criticalInverseTemperature * data.phononCutoff = -(x + x) := by
    dsimp [x]; ring
  change 1 - Real.tanh x <= _
  rw [tail, exponent, Real.exp_neg, Real.exp_add]
  simpa [pow_two, div_eq_mul_inv] using estimate

/-- This is the finite heat-jump, zero-field transition described in section III,
not a definition of every transition called second order in physics. -/
def SecondOrderCriticalPointAt (data : Data) : Prop :=
  data.gap data.criticalTemperature = 0 ∧
    Tendsto data.gap data.criticalApproach (𝓝 0) ∧
    Tendsto (fun temperature => data.pairedFreeEnergy temperature - data.normalFreeEnergy temperature)
      data.criticalApproach (𝓝 0) ∧
    Tendsto (fun temperature => data.pairedEntropy temperature - data.normalEntropy temperature)
      data.criticalApproach (𝓝 0) ∧
    ContinuousAt data.normalHeat data.criticalTemperature ∧
    0 < data.criticalHeatJump ∧
    Tendsto data.pairedHeat data.criticalApproach
      (𝓝 (data.normalHeat data.criticalTemperature + data.criticalHeatJump))

theorem gap_closure_and_the_envelope_calculation_give_free_energy_and_entropy_matching
    (data : Data) (critical : 0 < data.criticalTemperature)
    (window : data.criticalTemperature < data.temperatureCeiling)
    (closure : Tendsto data.gap data.criticalApproach (𝓝 0))
    (regularity : data.ThermodynamicRegularityAt) :
    Tendsto (fun temperature => data.pairedFreeEnergy temperature - data.normalFreeEnergy temperature)
      data.criticalApproach (𝓝 0) ∧
    Tendsto (fun temperature => data.pairedEntropy temperature - data.normalEntropy temperature)
      data.criticalApproach (𝓝 0) := by
  have temperature : Tendsto (fun value : Real => value) data.criticalApproach (𝓝 data.criticalTemperature) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have pairedPoint := temperature.prodMk_nhds closure
  have normalPoint := temperature.prodMk_nhds (tendsto_const_nhds (x := (0 : Real)))
  have pairedEnergy := regularity.1.tendsto.comp pairedPoint
  have normalEnergy := regularity.1.tendsto.comp normalPoint
  have pairedEntropy := regularity.2.1.tendsto.comp pairedPoint
  have normalEntropy := regularity.2.1.tendsto.comp normalPoint
  have physical : ∀ᶠ value in data.criticalApproach, 0 < value :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds critical)
  have below : ∀ᶠ value in data.criticalApproach, value < data.criticalTemperature := self_mem_nhdsWithin
  have envelope : (fun value => data.partialEntropy value (data.gap value)) =ᶠ[data.criticalApproach]
      data.pairedEntropy := by
    filter_upwards [physical, below] with value positive small
    dsimp [partialEntropy, Data.pairedEntropy]
    rw [(regularity.2.2.2 value positive (small.trans window)).2.2 small |>.1.deriv]
  constructor
  · simpa [Data.pairedFreeEnergy, normalFreeEnergy] using pairedEnergy.sub normalEnergy
  · have paired := pairedEntropy.congr' envelope
    simpa [partialEntropy, Data.normalEntropy, normalFreeEnergy] using paired.sub normalEntropy

theorem the_actual_squared_gap_slope_gives_a_positive_heat_jump
    (data : Data) (domain : data.PhysicalDomainAt) (slope : data.CriticalGapSlopeAt) :
    data.squaredGapSlope = data.criticalSlopeCoefficient / data.criticalInverseTemperature ^ 3 ∧
      0 < data.criticalHeatJump := by
  have inversePositive : 0 < data.criticalInverseTemperature :=
    one_div_pos.mpr (mul_pos domain.1 domain.2.2.2.2)
  have derivative : data.squaredGapSlope = data.criticalSlopeCoefficient / data.criticalInverseTemperature ^ 3 :=
    slope.2.derivWithin (uniqueDiffWithinAt_Ici _)
  refine ⟨derivative, ?_⟩
  have shell := data.the_finite_thermal_shell_factor_is_positive_and_strictly_below_one domain
  dsimp [criticalHeatJump, leadingCriticalHeatJump]
  rw [derivative]
  exact mul_pos (mul_pos (mul_pos (mul_pos domain.1 domain.2.1) (pow_pos inversePositive 2))
    (div_pos slope.1 (pow_pos inversePositive 3))) shell.1

theorem retaining_a_finite_shell_does_not_give_the_exact_infinite_limit_heat_jump
    (data : Data) (domain : data.PhysicalDomainAt) (slope : data.CriticalGapSlopeAt) :
    0 < data.criticalHeatJump ∧ data.criticalHeatJump < data.leadingCriticalHeatJump ∧
      |data.criticalHeatJump - data.leadingCriticalHeatJump| <=
        data.leadingCriticalHeatJump * (2 * Real.exp (-data.criticalInverseTemperature * data.phononCutoff)) := by
  have positive := (data.the_actual_squared_gap_slope_gives_a_positive_heat_jump domain slope).2
  have shell := data.the_finite_thermal_shell_factor_is_positive_and_strictly_below_one domain
  have leading : 0 < data.leadingCriticalHeatJump :=
    (mul_pos_iff_of_pos_right shell.1).mp positive
  have strict : data.criticalHeatJump < data.leadingCriticalHeatJump := by
    change data.leadingCriticalHeatJump * data.criticalThermalShellFactor < _
    nlinarith
  refine ⟨positive, strict, ?_⟩
  rw [abs_of_neg (sub_neg.mpr strict)]
  have tail := data.the_thermal_shell_tail_has_an_actual_exponential_bound domain
  have estimate := mul_le_mul_of_nonneg_left tail.2 leading.le
  dsimp [criticalHeatJump] at *
  nlinarith

theorem actual_gap_and_thermal_calculations_establish_the_finite_jump_transition
    (data : Data) (domain : data.PhysicalDomainAt)
    (window : data.criticalTemperature < data.temperatureCeiling)
    (atCritical : data.gap data.criticalTemperature = 0)
    (profile : data.HasSquareRootLeadingProfile) (regularity : data.ThermodynamicRegularityAt)
    (slope : data.CriticalGapSlopeAt) (heat : data.HeatCalculationAt) :
    data.SecondOrderCriticalPointAt := by
  have closure := data.a_square_root_leading_profile_derives_actual_gap_closure domain.1 domain.2.2.2.2 profile
  have matching := data.gap_closure_and_the_envelope_calculation_give_free_energy_and_entropy_matching
    domain.2.2.2.2 window closure regularity
  have positive := data.the_actual_squared_gap_slope_gives_a_positive_heat_jump domain slope
  have temperature : Tendsto (fun value : Real => value) data.criticalApproach (𝓝 data.criticalTemperature) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have normal := regularity.2.2.1.tendsto.comp temperature
  refine ⟨atCritical, closure, matching.1, matching.2, regularity.2.2.1, positive.2, ?_⟩
  have sum := normal.add heat
  convert sum using 1
  simp [heatDifference]

def GapKernelCalculusAt (data : Data) (temperature : Real) : Prop :=
  (∀ gap, 0 <= gap -> IntervalIntegrable (data.gapIntegrand temperature gap)
    MeasureTheory.volume 0 data.phononCutoff) ∧
    StrictAntiOn (data.gapIntegral temperature) (Ici 0)

def SelectedGapFamilyAt (data : Data) : Prop :=
  ∀ temperature, 0 < temperature -> temperature < data.temperatureCeiling ->
    0 <= data.gap temperature ∧ data.UndividedGapEquationAt temperature (data.gap temperature) ∧
      (temperature < data.criticalTemperature -> 0 < data.gap temperature)

theorem the_critical_equation_is_a_limit_not_division_by_the_zero_gap
    (data : Data) (domain : data.PhysicalDomainAt)
    (window : data.criticalTemperature < data.temperatureCeiling)
    (selected : data.SelectedGapFamilyAt) (profile : data.HasSquareRootLeadingProfile)
    (kernelContinuous : ContinuousAt (fun point : Real × Real => data.gapIntegral point.1 point.2)
      (data.criticalTemperature, 0)) : data.DividedGapEquationAt data.criticalTemperature 0 := by
  letI : data.criticalApproach.NeBot := data.the_critical_approach_is_nontrivial
  have temperature : Tendsto (fun value : Real => value) data.criticalApproach (𝓝 data.criticalTemperature) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have closure := data.a_square_root_leading_profile_derives_actual_gap_closure domain.1 domain.2.2.2.2 profile
  have integralLimit := kernelContinuous.tendsto.comp (temperature.prodMk_nhds closure)
  have physical : ∀ᶠ value in data.criticalApproach, 0 < value :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds domain.2.2.2.2)
  have below : ∀ᶠ value in data.criticalApproach, value < data.criticalTemperature := self_mem_nhdsWithin
  have equal : (fun value => data.gapIntegral value (data.gap value)) =ᶠ[data.criticalApproach]
      (fun _ => data.inversePairingStrength) := by
    filter_upwards [physical, below] with value positive small
    have input := selected value positive (small.trans window)
    exact data.a_nonzero_gap_allows_division_of_the_actual_gap_equation value _
      (input.2.2 small).ne' input.2.1
  have constant := tendsto_const_nhds.congr' equal.symm
  exact tendsto_nhds_unique integralLimit constant

/-- Lower analytic and numerical inputs from (3.16)-(3.31) and (3.45)-(3.49).
The minimized phase and thermodynamic transition are not supplied as inputs. -/
def SourceCalculationAt (data : Data) : Prop :=
  data.PhysicalDomainAt ∧ data.magneticField = 0 ∧ data.criticalTemperature < data.temperatureCeiling ∧
    data.SelectedGapFamilyAt ∧
    (∀ temperature, 0 < temperature -> temperature < data.temperatureCeiling -> data.GapKernelCalculusAt temperature) ∧
    (∀ temperature, 0 < temperature -> temperature < data.temperatureCeiling -> data.FreeEnergyGradientAt temperature) ∧
    (∀ temperature, 0 < temperature -> temperature < data.temperatureCeiling -> data.PairResponsePositiveAt temperature) ∧
    (∀ temperature, 0 < temperature -> temperature < data.temperatureCeiling -> data.SourceFreeEnergyFunctionalAt temperature) ∧
    ContinuousAt (fun point : Real × Real => data.gapIntegral point.1 point.2) (data.criticalTemperature, 0) ∧
    (∀ temperature, data.criticalTemperature < temperature -> temperature < data.temperatureCeiling ->
      data.gapIntegral temperature 0 <= data.inversePairingStrength) ∧
    data.HasSquareRootLeadingProfile ∧ data.PrintedGapCoefficientControlledAt ∧
    data.ThermodynamicRegularityAt ∧ data.CriticalGapSlopeAt ∧
    data.PrintedSlopeCoefficientControlledAt ∧ data.HeatCalculationAt

def NonvacuousFiniteTemperatureTransitionAt (data : Data) : Prop :=
  data.PhysicalDomainAt ∧ data.magneticField = 0 ∧ data.criticalTemperature < data.temperatureCeiling ∧
    (∀ temperature, 0 < temperature -> temperature < data.temperatureCeiling -> data.SourceFreeEnergyFunctionalAt temperature) ∧
    data.HasSquareRootLeadingProfile ∧ data.PrintedGapCoefficientControlledAt ∧
    data.CriticalGapSlopeAt ∧ data.PrintedSlopeCoefficientControlledAt ∧
    data.DividedGapEquationAt data.criticalTemperature 0 ∧
    (∀ temperature, 0 < temperature -> temperature < data.criticalTemperature ->
      0 < data.gap temperature ∧ data.DividedGapEquationAt temperature (data.gap temperature) ∧
        data.FreeEnergyMinimumAt temperature (data.gap temperature)) ∧
    (∀ temperature, data.criticalTemperature <= temperature -> temperature < data.temperatureCeiling ->
      data.gap temperature = 0 ∧ data.FreeEnergyMinimumAt temperature 0 ∧
        ∀ gap, 0 < gap -> ¬data.DividedGapEquationAt temperature gap) ∧
    data.SecondOrderCriticalPointAt

theorem the_source_calculations_derive_both_equilibrium_phases_and_the_transition
    (data : Data) (calculation : data.SourceCalculationAt) : data.NonvacuousFiniteTemperatureTransitionAt := by
  rcases calculation with ⟨domain, zeroField, window, selected, kernels, gradients, responses, functional, kernelContinuous, normalBounds,
    profile, coefficient, regularity, slope, slopeEstimate, heat⟩
  have criticalEquation := data.the_critical_equation_is_a_limit_not_division_by_the_zero_gap
    domain window selected profile kernelContinuous
  have below : ∀ temperature, 0 < temperature -> temperature < data.criticalTemperature ->
      0 < data.gap temperature ∧ data.DividedGapEquationAt temperature (data.gap temperature) ∧
        data.FreeEnergyMinimumAt temperature (data.gap temperature) := by
    intro temperature positive small
    have inside := small.trans window
    have gapPositive := (selected temperature positive inside).2.2 small
    have equation := data.a_nonzero_gap_allows_division_of_the_actual_gap_equation temperature _
      gapPositive.ne' (selected temperature positive inside).2.1
    exact ⟨gapPositive, equation,
      (data.a_positive_solution_and_the_kernel_order_select_the_equilibrium_minimum temperature _
        domain.2.1 domain.2.2.1 (responses temperature positive inside) gapPositive equation
        (kernels temperature positive inside).2 (gradients temperature positive inside)).1⟩
  have above : ∀ temperature, data.criticalTemperature <= temperature -> temperature < data.temperatureCeiling ->
      data.gap temperature = 0 ∧ data.FreeEnergyMinimumAt temperature 0 ∧
        ∀ gap, 0 < gap -> ¬data.DividedGapEquationAt temperature gap := by
    intro temperature above inside
    have positive := domain.2.2.2.2.trans_le above
    have bound : data.gapIntegral temperature 0 <= data.inversePairingStrength := by
      rcases eq_or_lt_of_le above with equal | greater
      · subst temperature
        exact le_of_eq criticalEquation
      · exact normalBounds temperature greater inside
    have none := data.the_critical_kernel_bound_excludes_every_positive_gap temperature
      (kernels temperature positive inside).2 bound
    exact ⟨data.no_positive_solution_forces_a_nonnegative_selected_solution_to_zero temperature _
        (selected temperature positive inside).1 (selected temperature positive inside).2.1 none,
      data.the_critical_kernel_bound_selects_the_normal_free_energy_minimum temperature domain.2.1
        domain.2.2.1 (responses temperature positive inside)
        (kernels temperature positive inside).2 bound (gradients temperature positive inside), none⟩
  exact ⟨domain, zeroField, window, functional, profile, coefficient, slope, slopeEstimate, criticalEquation, below, above,
    data.actual_gap_and_thermal_calculations_establish_the_finite_jump_transition domain window
      (above data.criticalTemperature le_rfl window).1 profile regularity slope heat⟩

end Data

namespace Controls

/-- Diagnostic thermodynamics, not a solution of the microscopic gap integral. -/
def trialData (weight : Real) : Data where
  boltzmannConstant := 1
  densityOfStates := 1
  attractiveCoupling := 1
  phononCutoff := 2
  criticalTemperature := 1
  temperatureCeiling := 2
  magneticField := 0
  gap := fun temperature => Real.sqrt (1 - temperature)
  freeEnergy := fun temperature gap => -temperature ^ 2 + weight * (gap ^ 4 - 2 * (1 - temperature) * gap ^ 2)
  criticalCoefficient := 1
  criticalCoefficientError := 3
  criticalSlopeCoefficient := 1
  criticalSlopeCoefficientError := 10

def constantGap : Data := { trialData 1 with gap := fun _ => 1 }
def endpointGap : Data := { trialData 1 with gap := fun temperature => if temperature < 1 then 1 else 0 }

theorem a_positive_subcritical_gap_does_not_force_a_zero_critical_endpoint :
    0 < constantGap.gap (1 / 2) ∧ constantGap.gap constantGap.criticalTemperature ≠ 0 := by
  norm_num [constantGap, trialData]

theorem a_zero_endpoint_does_not_force_the_actual_gap_to_close_continuously :
    endpointGap.gap endpointGap.criticalTemperature = 0 ∧
      (∀ temperature, 0 < temperature -> temperature < endpointGap.criticalTemperature -> 0 < endpointGap.gap temperature) ∧
      ¬Tendsto endpointGap.gap endpointGap.criticalApproach (𝓝 0) := by
  have limit : Tendsto endpointGap.gap endpointGap.criticalApproach (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [show ∀ᶠ temperature in endpointGap.criticalApproach, temperature < 1 from self_mem_nhdsWithin]
      with temperature below
    simp [endpointGap, below]
  refine ⟨by norm_num [endpointGap, trialData], ?_, ?_⟩
  · intro temperature _positive below
    simp only [endpointGap, trialData] at below ⊢
    simp [below]
  · intro closure
    letI := endpointGap.the_critical_approach_is_nontrivial
    have impossible := tendsto_nhds_unique limit closure
    norm_num at impossible

theorem a_zero_endpoint_does_not_supply_a_square_root_leading_profile :
    endpointGap.gap endpointGap.criticalTemperature = 0 ∧ ¬endpointGap.HasSquareRootLeadingProfile := by
  refine ⟨a_zero_endpoint_does_not_force_the_actual_gap_to_close_continuously.1, ?_⟩
  intro profile
  exact a_zero_endpoint_does_not_force_the_actual_gap_to_close_continuously.2.2
    (endpointGap.a_square_root_leading_profile_derives_actual_gap_closure
      (by norm_num [endpointGap, trialData]) (by norm_num [endpointGap, trialData]) profile)

def correctedProfile : Data :=
  { trialData 1 with
    gap := fun temperature => (16 / 5 : Real) * Real.sqrt (1 - temperature) * (1 + Real.sqrt (1 - temperature))
    criticalCoefficient := 16 / 5
    criticalCoefficientError := 0 }

theorem the_corrected_curve_has_the_printed_leading_coefficient :
    correctedProfile.HasSquareRootLeadingProfile ∧ correctedProfile.PrintedGapCoefficientControlledAt := by
  have temperature : Tendsto (fun value : Real => value) correctedProfile.criticalApproach (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have root : Tendsto (fun value => Real.sqrt (1 - value)) correctedProfile.criticalApproach (𝓝 0) := by
    simpa using (temperature.const_sub 1).sqrt
  refine ⟨⟨by norm_num [correctedProfile], ?_⟩, by norm_num [Data.PrintedGapCoefficientControlledAt, correctedProfile]⟩
  have limit := (root.const_add 1).const_mul (16 / 5 : Real)
  apply (show Tendsto (fun value => (16 / 5 : Real) * (1 + Real.sqrt (1 - value)))
    correctedProfile.criticalApproach (𝓝 (16 / 5)) from by simpa using limit).congr'
  filter_upwards [show ∀ᶠ value in correctedProfile.criticalApproach, value < 1 from self_mem_nhdsWithin]
    with value below
  have nonzero := (Real.sqrt_pos.mpr (sub_pos.mpr below)).ne'
  dsimp [correctedProfile, trialData, Data.criticalScale]
  field_simp

theorem a_genuine_leading_profile_does_not_make_the_selected_finite_temperature_formula_exact :
    correctedProfile.HasSquareRootLeadingProfile ∧ correctedProfile.PrintedGapCoefficientControlledAt ∧
      correctedProfile.gap (3 / 4) - correctedProfile.printedGapPrediction (3 / 4) = 4 / 5 := by
  refine ⟨the_corrected_curve_has_the_printed_leading_coefficient.1,
    the_corrected_curve_has_the_printed_leading_coefficient.2, ?_⟩
  norm_num [correctedProfile, trialData, Data.printedGapPrediction, Data.criticalScale, Real.sqrt_div]

theorem the_trial_data_have_a_physical_thermal_domain (weight : Real) : (trialData weight).PhysicalDomainAt := by
  norm_num [Data.PhysicalDomainAt, trialData]

theorem the_trial_fixed_gap_free_energy_has_its_actual_temperature_derivative (weight temperature gap : Real) :
    HasDerivAt (fun value => (trialData weight).freeEnergy value gap)
      (-2 * temperature + 2 * weight * gap ^ 2) temperature := by
  convert ((hasDerivAt_id temperature).pow 2).neg.add
    (((hasDerivAt_const temperature (gap ^ 4)).sub
      (((hasDerivAt_id temperature).const_sub 1).const_mul (2 * gap ^ 2))).const_mul weight) using 1 <;>
    (try funext value) <;> dsimp [trialData] <;> ring

theorem the_trial_partial_entropy_is_computed (weight temperature gap : Real) :
    (trialData weight).partialEntropy temperature gap = 2 * temperature - 2 * weight * gap ^ 2 := by
  rw [Data.partialEntropy, (the_trial_fixed_gap_free_energy_has_its_actual_temperature_derivative weight temperature gap).deriv]
  ring

theorem the_trial_normal_entropy_is_computed (weight temperature : Real) :
    (trialData weight).normalEntropy temperature = 2 * temperature := by
  change -deriv (fun value => (trialData weight).freeEnergy value 0) temperature = _
  rw [(the_trial_fixed_gap_free_energy_has_its_actual_temperature_derivative weight temperature 0).deriv]
  ring

theorem the_trial_normal_heat_is_computed (weight temperature : Real) :
    (trialData weight).normalHeat temperature = 2 * temperature := by
  have entropy : (trialData weight).normalEntropy = fun value => 2 * value :=
    funext (the_trial_normal_entropy_is_computed weight)
  have derivative : HasDerivAt (fun value : Real => 2 * value) 2 temperature := by
    simpa using (hasDerivAt_id temperature).const_mul 2
  rw [Data.normalHeat, entropy, derivative.deriv]
  ring

theorem the_trial_paired_energy_is_computed_below_critical
    (weight temperature : Real) (below : temperature < 1) :
    (trialData weight).pairedFreeEnergy temperature = -temperature ^ 2 - weight * (1 - temperature) ^ 2 := by
  have square := Real.sq_sqrt (sub_nonneg.mpr below.le)
  dsimp [Data.pairedFreeEnergy, trialData]
  rw [show Real.sqrt (1 - temperature) ^ 4 = (Real.sqrt (1 - temperature) ^ 2) ^ 2 by ring, square]
  ring

theorem the_trial_paired_energy_derivative_is_computed_below_critical
    (weight temperature : Real) (below : temperature < 1) :
    HasDerivAt (trialData weight).pairedFreeEnergy (-2 * temperature + 2 * weight * (1 - temperature)) temperature := by
  have smooth : HasDerivAt (fun value : Real => -value ^ 2 - weight * (1 - value) ^ 2)
      (-2 * temperature + 2 * weight * (1 - temperature)) temperature := by
    convert ((hasDerivAt_id temperature).pow 2).neg.sub
      ((((hasDerivAt_id temperature).const_sub 1).pow 2).const_mul weight) using 1
    dsimp
    ring
  apply smooth.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds below] with value small
  exact the_trial_paired_energy_is_computed_below_critical weight value small

theorem the_trial_paired_entropy_is_computed_below_critical
    (weight temperature : Real) (below : temperature < 1) :
    (trialData weight).pairedEntropy temperature = 2 * temperature - 2 * weight * (1 - temperature) := by
  rw [Data.pairedEntropy, (the_trial_paired_energy_derivative_is_computed_below_critical weight temperature below).deriv]
  ring

theorem the_trial_paired_entropy_derivative_is_computed_below_critical
    (weight temperature : Real) (below : temperature < 1) :
    HasDerivAt (trialData weight).pairedEntropy (2 + 2 * weight) temperature := by
  have smooth : HasDerivAt (fun value : Real => 2 * value - 2 * weight * (1 - value)) (2 + 2 * weight) temperature := by
    convert ((hasDerivAt_id temperature).const_mul 2).sub
      (((hasDerivAt_id temperature).const_sub 1).const_mul (2 * weight)) using 1
    ring
  apply smooth.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds below] with value small
  exact the_trial_paired_entropy_is_computed_below_critical weight value small

theorem the_trial_paired_heat_is_computed_below_critical
    (weight temperature : Real) (below : temperature < 1) :
    (trialData weight).pairedHeat temperature = (2 + 2 * weight) * temperature := by
  rw [Data.pairedHeat, (the_trial_paired_entropy_derivative_is_computed_below_critical weight temperature below).deriv]
  ring

theorem the_trial_gap_has_an_actual_square_root_profile (weight : Real) :
    (trialData weight).HasSquareRootLeadingProfile := by
  refine ⟨by norm_num [trialData], ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ value in (trialData weight).criticalApproach, value < 1 from self_mem_nhdsWithin]
    with value below
  have nonzero := (Real.sqrt_pos.mpr (sub_pos.mpr below)).ne'
  simp [trialData, Data.criticalScale, nonzero]

theorem the_trial_squared_gap_derivative_is_computed (weight : Real) :
    (trialData weight).CriticalGapSlopeAt := by
  have smooth : HasDerivAt (fun inverse : Real => 1 - 1 / inverse) 1 1 := by
    convert ((hasDerivAt_id (1 : Real)).inv (by norm_num)).const_sub 1 using 1 <;> norm_num
  have represented : ∀ inverse ∈ Ici (1 : Real),
      (trialData weight).gapAtInverseTemperature inverse ^ 2 = 1 - 1 / inverse := by
    intro inverse above
    have positive : 0 < inverse := lt_of_lt_of_le (by norm_num) above
    have ratio : 1 / inverse <= (1 : Real) := (div_le_one positive).mpr above
    simpa [Data.gapAtInverseTemperature, trialData] using Real.sq_sqrt (sub_nonneg.mpr ratio)
  refine ⟨by norm_num [trialData], ?_⟩
  convert smooth.hasDerivWithinAt.congr represented (represented 1 (le_refl (1 : Real))) using 1 <;>
    norm_num [trialData, Data.criticalInverseTemperature, Data.inverseTemperature]

theorem the_trial_thermodynamic_regularity_is_realized (weight : Real) :
    (trialData weight).ThermodynamicRegularityAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [trialData]; fun_prop
  · simp_rw [the_trial_partial_entropy_is_computed]; fun_prop
  · have normal : (trialData weight).normalHeat = fun value => 2 * value :=
      funext (the_trial_normal_heat_is_computed weight)
    rw [normal]; fun_prop
  · intro temperature _positive _inside
    refine ⟨fun gap _physical => (the_trial_fixed_gap_free_energy_has_its_actual_temperature_derivative weight temperature gap).differentiableAt, ?_, ?_⟩
    · have entropy : (trialData weight).normalEntropy = fun value => 2 * value :=
        funext (the_trial_normal_entropy_is_computed weight)
      rw [entropy]; fun_prop
    · intro below
      refine ⟨?_, (the_trial_paired_entropy_derivative_is_computed_below_critical weight temperature below).differentiableAt⟩
      rw [(the_trial_fixed_gap_free_energy_has_its_actual_temperature_derivative weight temperature _).deriv]
      have square : (trialData weight).gap temperature ^ 2 = 1 - temperature :=
        Real.sq_sqrt (sub_nonneg.mpr below.le)
      rw [square]
      exact the_trial_paired_energy_derivative_is_computed_below_critical weight temperature below

def finiteJumpTrial : Data := trialData (Real.tanh 1 / 2)

theorem the_trial_heat_calculation_is_realized : finiteJumpTrial.HeatCalculationAt := by
  have temperature : Tendsto (fun value : Real => value) finiteJumpTrial.criticalApproach (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have limit := temperature.const_mul (Real.tanh 1)
  have slope := (finiteJumpTrial.the_actual_squared_gap_slope_gives_a_positive_heat_jump
    (the_trial_data_have_a_physical_thermal_domain _) (the_trial_squared_gap_derivative_is_computed _)).1
  have jump : finiteJumpTrial.criticalHeatJump = Real.tanh 1 := by
    rw [Data.criticalHeatJump, Data.leadingCriticalHeatJump, slope]
    norm_num [finiteJumpTrial, trialData, Data.criticalInverseTemperature, Data.inverseTemperature, Data.criticalThermalShellFactor]
  rw [Data.HeatCalculationAt, jump]
  apply (show Tendsto (fun value => Real.tanh 1 * value) finiteJumpTrial.criticalApproach (𝓝 (Real.tanh 1)) from by simpa using limit).congr'
  filter_upwards [show ∀ᶠ value in finiteJumpTrial.criticalApproach, value < 1 from self_mem_nhdsWithin]
    with value below
  rw [Data.heatDifference, finiteJumpTrial,
    the_trial_paired_heat_is_computed_below_critical _ _ below, the_trial_normal_heat_is_computed]
  ring

theorem actual_trial_thermodynamics_realizes_a_finite_heat_jump_transition :
    finiteJumpTrial.SecondOrderCriticalPointAt :=
  finiteJumpTrial.actual_gap_and_thermal_calculations_establish_the_finite_jump_transition
    (the_trial_data_have_a_physical_thermal_domain _) (by norm_num [finiteJumpTrial, trialData])
    (by norm_num [finiteJumpTrial, trialData]; rfl) (the_trial_gap_has_an_actual_square_root_profile _)
    (the_trial_thermodynamic_regularity_is_realized _) (the_trial_squared_gap_derivative_is_computed _)
    the_trial_heat_calculation_is_realized

theorem the_trial_gap_minimizes_actual_free_energy_below_critical
    (weight temperature : Real) (positive : 0 < weight) (below : temperature < 1) :
    (trialData weight).FreeEnergyMinimumAt temperature ((trialData weight).gap temperature) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  intro gap _physical
  have selected := the_trial_paired_energy_is_computed_below_critical weight temperature below
  change (trialData weight).pairedFreeEnergy temperature <= _
  rw [selected]
  have bound := mul_nonneg positive.le (sq_nonneg (gap ^ 2 - (1 - temperature)))
  dsimp [trialData]
  nlinarith

theorem the_trial_normal_state_minimizes_actual_free_energy_above_critical
    (weight temperature : Real) (positive : 0 < weight) (above : 1 <= temperature) :
    (trialData weight).FreeEnergyMinimumAt temperature 0 := by
  refine ⟨le_rfl, ?_⟩
  intro gap _physical
  dsimp [trialData]
  have bound := mul_nonneg positive.le (sq_nonneg (gap ^ 2))
  have correction := mul_nonneg positive.le (mul_nonneg (sub_nonneg.mpr above) (sq_nonneg gap))
  nlinarith

def printedLeadingCurve : Data :=
  { trialData 1 with
    gap := fun temperature => (16 / 5 : Real) * Real.sqrt (1 - temperature)
    criticalCoefficient := 16 / 5
    criticalCoefficientError := 0
    criticalSlopeCoefficient := 51 / 5
    criticalSlopeCoefficientError := 0 }

theorem the_exact_printed_curve_has_its_actual_squared_gap_derivative :
    HasDerivWithinAt (fun inverse => printedLeadingCurve.gapAtInverseTemperature inverse ^ 2)
      (256 / 25) (Ici printedLeadingCurve.criticalInverseTemperature) printedLeadingCurve.criticalInverseTemperature := by
  have base := (the_trial_squared_gap_derivative_is_computed 1).2
  have scaled := base.const_mul ((16 / 5 : Real) ^ 2)
  convert scaled using 1 <;> dsimp [printedLeadingCurve, trialData, Data.gapAtInverseTemperature,
    Data.criticalInverseTemperature, Data.inverseTemperature]
  · funext inverse; ring
  · norm_num

theorem the_printed_coefficients_are_not_jointly_exact_for_the_printed_curve :
    (∀ temperature, printedLeadingCurve.gap temperature = printedLeadingCurve.printedGapPrediction temperature) ∧
      printedLeadingCurve.squaredGapSlope = 256 / 25 ∧ ¬printedLeadingCurve.CriticalGapSlopeAt := by
  have derivative := the_exact_printed_curve_has_its_actual_squared_gap_derivative.derivWithin (uniqueDiffWithinAt_Ici _)
  refine ⟨?_, derivative, ?_⟩
  · intro temperature
    simp [printedLeadingCurve, trialData, Data.printedGapPrediction, Data.criticalScale]
  · intro claimed
    have other := claimed.2.derivWithin (uniqueDiffWithinAt_Ici _)
    rw [derivative] at other
    norm_num [printedLeadingCurve, trialData, Data.criticalInverseTemperature, Data.inverseTemperature] at other

def unstableTrial : Data :=
  { trialData 1 with freeEnergy := fun _ gap => (gap ^ 2 - 1) ^ 4 - (gap ^ 2 - 1) ^ 2 }

theorem a_positive_stationary_point_need_not_minimize_the_actual_free_energy :
    HasDerivAt (unstableTrial.freeEnergy (1 / 2)) 0 1 ∧
      ¬unstableTrial.FreeEnergyMinimumAt (1 / 2) 1 := by
  refine ⟨?_, ?_⟩
  · have derivative := ((((hasDerivAt_id (1 : Real)).pow 2).sub_const 1).pow 4).sub
      ((((hasDerivAt_id (1 : Real)).pow 2).sub_const 1).pow 2)
    convert derivative using 1
    norm_num [unstableTrial, trialData]
  · intro minimum
    have competitor := minimum.2 (1 / 2) (by norm_num)
    norm_num [unstableTrial, trialData] at competitor
    exact (not_le_of_gt (show (-(63 / 256 : Real)) < 0 from
      neg_neg_of_pos (div_pos (by norm_num) (by norm_num)))) competitor

def incompleteTrialFamily : Data := { trialData 1 with freeEnergy := fun _ gap => gap ^ 2 }
def competitorEnergy : Bool -> Real | false => 0 | true => -1

theorem a_gap_family_minimum_does_not_cover_an_unrepresented_lower_energy_state :
    incompleteTrialFamily.FreeEnergyMinimumAt (1 / 2) 0 ∧
      competitorEnergy false = incompleteTrialFamily.freeEnergy (1 / 2) 0 ∧
      ¬(∀ state : Bool, competitorEnergy false <= competitorEnergy state) ∧
      ¬(∀ state : Bool, ∃ gap, 0 <= gap ∧ incompleteTrialFamily.freeEnergy (1 / 2) gap <= competitorEnergy state) := by
  refine ⟨⟨le_rfl, ?_⟩, by norm_num [competitorEnergy, incompleteTrialFamily], ?_, ?_⟩
  · intro gap _physical
    simpa [incompleteTrialFamily] using sq_nonneg gap
  · intro minimum
    have other := minimum true
    norm_num [competitorEnergy] at other
  · intro complete
    obtain ⟨gap, _physical, lower⟩ := complete true
    have nonnegative := sq_nonneg gap
    dsimp [incompleteTrialFamily, competitorEnergy] at lower
    linarith

def higherOrderTrial : Data :=
  { trialData 1 with
    gap := fun temperature => Real.sqrt ((1 - temperature) ^ 3)
    freeEnergy := fun temperature gap => -temperature ^ 2 + gap ^ 4 - 2 * (1 - temperature) ^ 3 * gap ^ 2 }

theorem the_higher_order_trial_paired_energy_is_computed
    (temperature : Real) (below : temperature < 1) :
    higherOrderTrial.pairedFreeEnergy temperature = -temperature ^ 2 - (1 - temperature) ^ 6 := by
  have square := Real.sq_sqrt (pow_nonneg (sub_nonneg.mpr below.le) 3)
  dsimp [higherOrderTrial, Data.pairedFreeEnergy]
  rw [show Real.sqrt ((1 - temperature) ^ 3) ^ 4 = (Real.sqrt ((1 - temperature) ^ 3) ^ 2) ^ 2 by ring, square]
  ring

theorem the_higher_order_trial_normal_free_energy_is_the_same_normal_branch :
    higherOrderTrial.normalFreeEnergy = (trialData 1).normalFreeEnergy := by
  funext temperature
  simp [Data.normalFreeEnergy, higherOrderTrial, trialData]

theorem the_higher_order_trial_normal_entropy_and_heat_are_computed (temperature : Real) :
    higherOrderTrial.normalEntropy temperature = 2 * temperature ∧
      higherOrderTrial.normalHeat temperature = 2 * temperature := by
  have entropy : higherOrderTrial.normalEntropy = (trialData 1).normalEntropy := by
    unfold Data.normalEntropy
    rw [the_higher_order_trial_normal_free_energy_is_the_same_normal_branch]
  refine ⟨?_, ?_⟩
  · rw [entropy, the_trial_normal_entropy_is_computed]
  · unfold Data.normalHeat
    rw [entropy]
    exact the_trial_normal_heat_is_computed 1 temperature

theorem the_higher_order_trial_paired_entropy_is_computed
    (temperature : Real) (below : temperature < 1) :
    higherOrderTrial.pairedEntropy temperature = 2 * temperature - 6 * (1 - temperature) ^ 5 := by
  have derivative : HasDerivAt (fun value : Real => -value ^ 2 - (1 - value) ^ 6)
      (-2 * temperature + 6 * (1 - temperature) ^ 5) temperature := by
    convert ((hasDerivAt_id temperature).pow 2).neg.sub (((hasDerivAt_id temperature).const_sub 1).pow 6) using 1
    dsimp
    ring
  have actual := derivative.congr_of_eventuallyEq (show higherOrderTrial.pairedFreeEnergy =ᶠ[𝓝 temperature]
      (fun value => -value ^ 2 - (1 - value) ^ 6) from by
    filter_upwards [Iio_mem_nhds below] with value small
    exact the_higher_order_trial_paired_energy_is_computed value small)
  rw [Data.pairedEntropy, actual.deriv]
  ring

theorem the_higher_order_trial_heat_difference_is_computed
    (temperature : Real) (below : temperature < 1) :
    higherOrderTrial.heatDifference temperature = 30 * temperature * (1 - temperature) ^ 4 := by
  have derivative : HasDerivAt (fun value : Real => 2 * value - 6 * (1 - value) ^ 5)
      (2 + 30 * (1 - temperature) ^ 4) temperature := by
    convert ((hasDerivAt_id temperature).const_mul 2).sub
      ((((hasDerivAt_id temperature).const_sub 1).pow 5).const_mul 6) using 1
    dsimp
    ring
  have actual := derivative.congr_of_eventuallyEq (show higherOrderTrial.pairedEntropy =ᶠ[𝓝 temperature]
      (fun value => 2 * value - 6 * (1 - value) ^ 5) from by
    filter_upwards [Iio_mem_nhds below] with value small
    exact the_higher_order_trial_paired_entropy_is_computed value small)
  rw [Data.heatDifference, Data.pairedHeat, actual.deriv,
    (the_higher_order_trial_normal_entropy_and_heat_are_computed temperature).2]
  ring

theorem the_higher_order_trial_closes_its_gap_and_matches_free_energy_and_entropy :
    higherOrderTrial.gap higherOrderTrial.criticalTemperature = 0 ∧
      Tendsto higherOrderTrial.gap higherOrderTrial.criticalApproach (𝓝 0) ∧
      Tendsto (fun temperature => higherOrderTrial.pairedFreeEnergy temperature - higherOrderTrial.normalFreeEnergy temperature)
        higherOrderTrial.criticalApproach (𝓝 0) ∧
      Tendsto (fun temperature => higherOrderTrial.pairedEntropy temperature - higherOrderTrial.normalEntropy temperature)
        higherOrderTrial.criticalApproach (𝓝 0) := by
  have temperature : Tendsto (fun value : Real => value) higherOrderTrial.criticalApproach (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have distance : Tendsto (fun value : Real => 1 - value) higherOrderTrial.criticalApproach (𝓝 0) := by
    simpa using temperature.const_sub 1
  refine ⟨by norm_num [higherOrderTrial, trialData]; rfl, ?_, ?_, ?_⟩
  · simpa [higherOrderTrial] using (distance.pow 3).sqrt
  · apply (show Tendsto (fun value => -(1 - value) ^ 6) higherOrderTrial.criticalApproach (𝓝 0)
      from by simpa using (distance.pow 6).neg).congr'
    filter_upwards [show ∀ᶠ value in higherOrderTrial.criticalApproach, value < 1 from self_mem_nhdsWithin]
      with value below
    rw [the_higher_order_trial_paired_energy_is_computed value below]
    dsimp [Data.normalFreeEnergy, higherOrderTrial]
    ring
  · apply (show Tendsto (fun value => -6 * (1 - value) ^ 5) higherOrderTrial.criticalApproach (𝓝 0)
      from by simpa using (distance.pow 5).const_mul (-6)).congr'
    filter_upwards [show ∀ᶠ value in higherOrderTrial.criticalApproach, value < 1 from self_mem_nhdsWithin]
      with value below
    rw [the_higher_order_trial_paired_entropy_is_computed value below,
      (the_higher_order_trial_normal_entropy_and_heat_are_computed value).1]
    ring

theorem the_higher_order_trial_selects_both_equilibrium_branches :
    (∀ temperature, temperature < 1 -> 0 < higherOrderTrial.gap temperature ∧
      higherOrderTrial.FreeEnergyMinimumAt temperature (higherOrderTrial.gap temperature)) ∧
    (∀ temperature, 1 <= temperature -> higherOrderTrial.gap temperature = 0 ∧
      higherOrderTrial.FreeEnergyMinimumAt temperature 0) := by
  constructor
  · intro temperature below
    refine ⟨Real.sqrt_pos.mpr (pow_pos (sub_pos.mpr below) 3), Real.sqrt_nonneg _, ?_⟩
    intro gap _physical
    change higherOrderTrial.pairedFreeEnergy temperature <= _
    rw [the_higher_order_trial_paired_energy_is_computed temperature below]
    have bound := sq_nonneg (gap ^ 2 - (1 - temperature) ^ 3)
    dsimp [higherOrderTrial]
    nlinarith
  · intro temperature above
    have cubic : (1 - temperature) ^ 3 <= 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr above) (sq_nonneg (1 - temperature))]
    refine ⟨Real.sqrt_eq_zero_of_nonpos cubic, le_rfl, ?_⟩
    intro gap _physical
    have correction := mul_nonpos_of_nonpos_of_nonneg cubic (sq_nonneg gap)
    have positive := sq_nonneg (gap ^ 2)
    dsimp [higherOrderTrial]
    nlinarith

theorem equilibrium_gap_closure_and_entropy_matching_do_not_force_a_positive_heat_jump :
    Tendsto higherOrderTrial.heatDifference higherOrderTrial.criticalApproach (𝓝 0) ∧
      ¬(∃ jump, 0 < jump ∧ Tendsto higherOrderTrial.heatDifference higherOrderTrial.criticalApproach (𝓝 jump)) := by
  have temperature : Tendsto (fun value : Real => value) higherOrderTrial.criticalApproach (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have distance : Tendsto (fun value : Real => 1 - value) higherOrderTrial.criticalApproach (𝓝 0) := by
    simpa using temperature.const_sub 1
  have limit : Tendsto higherOrderTrial.heatDifference higherOrderTrial.criticalApproach (𝓝 0) := by
    apply (show Tendsto (fun value => 30 * value * (1 - value) ^ 4) higherOrderTrial.criticalApproach (𝓝 0)
      from by simpa using (temperature.const_mul 30).mul (distance.pow 4)).congr'
    filter_upwards [show ∀ᶠ value in higherOrderTrial.criticalApproach, value < 1 from self_mem_nhdsWithin]
      with value below
    exact (the_higher_order_trial_heat_difference_is_computed value below).symm
  refine ⟨limit, ?_⟩
  rintro ⟨jump, positive, other⟩
  letI := higherOrderTrial.the_critical_approach_is_nontrivial
  have zero := tendsto_nhds_unique other limit
  linarith

end Controls

end

end Thermal

/--
Paper-local superconducting objects and predicates. The normal and
superconducting spectra are distinct, the variational state is not identified
with an exact eigenstate, and electromagnetic field expulsion requires an
explicit physical bridge from the calculated current response.
-/
structure SuperconductivityFramework (T : BCSTypes) where
  normalMetal : T.System
  superconductingMetal : T.System
  normalFermiSea : T.State
  pairedGroundState : T.State
  currentCarryingPairedState : T.State
  finiteTemperaturePairedState : T.State
  oppositeMomentumSpinPair : T.PairConfiguration
  currentCarryingPair : T.PairConfiguration
  selectedPersistentPairMomentum : T.Momentum
  netPairingInteraction : T.Interaction
  reducedPairHamiltonian : T.Hamiltonian
  weakCouplingRegime : T.Regime
  zeroTemperatureRegime : T.Regime
  finiteTemperatureRegime : T.Regime
  linearResponseRegime : T.Regime
  pureMetalRegime : T.Regime
  zeroTemperature : T.Temperature
  selectedLowTemperature : T.Temperature
  selectedSubcriticalTemperature : T.Temperature
  criticalTemperature : T.Temperature
  selectedResponseTemperature : T.Temperature
  zeroGap : T.Gap
  zeroTemperatureGap : T.Gap
  finiteTemperatureGap : T.Gap
  selectedQuasiparticle : T.Excitation
  selectedPairBreakingExcitation : T.Excitation
  selectedExcitedPair : T.Excitation
  selectedQuasiparticleMomentum : T.Momentum
  normalSpectrum : T.Spectrum
  superconductingSpectrum : T.Spectrum
  ultrasonicAbsorption : T.Process
  nuclearSpinRelaxation : T.Process
  electromagneticAbsorption : T.Process
  transverseCurrentMatrixElement : T.Process
  electromagneticResponse : T.Response
  paramagneticCurrent : T.Current
  diamagneticCurrent : T.Current
  inducedCurrent : T.Current
  persistentCurrent : T.Current
  transverseVectorPotential : T.Field
  pippardKernel : T.Kernel
  longWavelengthMeissnerFormulaReadout :
    LongWavelengthMeissnerFormulaReadout T
  equilibriumDataset : T.Dataset
  referenceIsotopeMetal : T.System
  comparisonIsotopeMetal : T.System
  boltzmannConstant : Real
  lowTemperatureSpecificHeatPrefactor : Real
  thermalData : Thermal.Data
  specificHeatJumpRatioError : Real

  systemDescribedBy : T.System → T.State → Prop
  descriptionValidIn : T.State → T.Regime → Prop
  temperatureRepresentsRegime : T.Temperature → T.Regime → Prop
  temperatureBelow : T.Temperature → T.Temperature → Prop
  temperatureAtOrAbove : T.Temperature → T.Temperature → Prop
  temperatureDependentPairedState : T.Temperature → T.State
  temperatureDependentNormalState : T.Temperature → T.State
  admissibleThermalStateAt : T.State → T.Temperature → Prop
  temperatureDependentGap : T.Temperature → T.Gap
  temperatureGapFamilyConvergesAt :
    (T.Temperature → T.State × T.Gap × T.Temperature) →
      T.Temperature → T.State × T.Gap → Prop

  virtualPhononExchangeAttractive : T.Interaction → Prop
  screenedCoulombRepulsionIncluded : T.Interaction → Prop
  attractionDominatesRepulsionInPhononShell : T.Interaction → Prop
  netAttractivePairInteraction : T.Interaction → Prop
  pairHasOppositeMomentum : T.PairConfiguration → Prop
  pairHasOppositeSpin : T.PairConfiguration → Prop
  pairHasZeroNetMomentum : T.PairConfiguration → Prop
  pairHasNetMomentum : T.PairConfiguration → T.Momentum → Prop
  pairMomentumNonzero : T.Momentum → Prop
  allVirtualPairsShareMomentum : T.State → T.Momentum → Prop
  reducedHamiltonianRetainsPairTransitions :
    T.Hamiltonian → T.PairConfiguration → T.Interaction → Prop
  omittedNonzeroPairMomentumTermsPerturbative :
    T.Hamiltonian → T.Regime → Prop

  linearCombinationOfPairConfigurations :
    T.State → T.PairConfiguration → Prop
  fixedParticleNumberState : T.State → Prop
  totalSpinZeroState : T.State → Prop
  variationalCandidateFor : T.State → T.Hamiltonian → Prop
  exactEigenstateOf : T.State → T.Hamiltonian → Prop
  stateEnergy : T.State → Real
  pairedStateEnergyLowerThanNormal : T.State → T.State → Prop
  coherentPairingCondensationEnergyCalculated : T.State → Prop
  generatedAtFinitePerturbativeOrder : T.State → Prop

  freeEnergyLocallyMinimizedAtPairMomentum :
    T.State → T.Momentum → Prop
  currentDeterminedByPairMomentum : T.Current → T.Momentum → Prop
  singleElectronScatteringPreservesPairMomentum :
    T.State → T.Momentum → Prop
  changingPairMomentumRequiresMacroscopicRearrangement :
    T.State → T.Momentum → Prop
  macroscopicRearrangementPresumedRare : T.State → T.Momentum → Prop
  metastableCurrentState : T.State → T.Current → Prop
  persistentCurrentExpectedFor : T.State → T.Current → Prop

  gapEquationProblemFor :
    T.State → T.Gap → T.Regime → Prop
  nontrivialGapSolutionAt :
    T.State → T.Gap → T.Regime → Prop
  gapMagnitude : T.Gap → Real
  densityOfStatesAtFermiValue : Real
  pairingMatrixElementValue : Real
  normalEnergyRelativeToFermiValue : T.Momentum → Real
  quasiparticleEnergyValue : T.Excitation → Real
  pairBreakingThresholdEnergyValue : T.Excitation → Real
  densityOfStatesAtFermiValueFor : T.System → Real → Prop
  pairingMatrixElementValueFor : T.Interaction → Real → Prop
  phononEnergyScaleValueFor : T.System → Real → Prop
  normalEnergyRelativeToFermiValueFor :
    T.Momentum → T.System → Real → Prop
  quasiparticleEnergyValueFor : T.Excitation → Real → Prop
  pairBreakingThresholdEnergyValueFor : T.Excitation → Real → Prop
  quasiparticleHasMomentum : T.Excitation → T.Momentum → Prop
  temperatureValue : T.Temperature → Real
  londonConstantValueAt : T.Temperature → Real
  londonRatioValueAt : T.Temperature → Real
  isotopeMass : T.System → Real
  phononEnergyScale : T.System → Real
  electronicPairingFactor : T.System → Real
  criticalTemperatureValueFor : T.System → Real
  freeEnergyValue : T.State → T.Temperature → Real
  criticalFieldMagnitude : T.System → T.Temperature → Real
  specificHeatValue : T.System → T.Temperature → Real
  finitePositiveGap : T.Gap → Prop
  excitationInSpectrum : T.Excitation → T.Spectrum → Prop
  spectrumGappedBy : T.Spectrum → T.Gap → Prop
  quasiparticleDispersionDerived :
    T.Excitation → T.Gap → T.Regime → Prop
  pairBreakingThresholdEqualsTwiceGap :
    T.Excitation → T.Gap → Prop
  normalSpectrumHasZeroGap : T.Spectrum → Prop

  thermodynamicPredictionsAgreeWith :
    T.System → T.Dataset → Prop

  excitedStatesCorrespondToNormalBlochExcitations :
    T.Spectrum → T.Spectrum → Prop
  processHasCoherenceCase : T.Process → BCSCoherenceCase → Prop
  coherenceFactorDerivedFor : BCSCoherenceCase → Prop
  coherenceChangesTransitionProbability :
    T.Process → T.Spectrum → Prop
  coherenceCasesYieldDifferentTransitionProbabilities :
    BCSCoherenceCase → BCSCoherenceCase → Prop
  zeroTemperatureAbsorptionRequiresPairBreakingThreshold :
    T.Process → T.Excitation → Prop
  coherencePredictionsSupportedBy : T.Dataset → Prop

  linearResponseCalculationAt :
    T.Response → T.Regime → Prop
  fieldStaticIn : T.Field → T.Regime → Prop
  fieldTransverseIn : T.Field → T.Regime → Prop
  currentDecomposesInto :
    T.Current → T.Current → T.Current → Prop
  inducedCurrentFunctionalOf :
    T.Current → T.Field → T.Kernel → Prop
  longWavelengthCurrentOpposesField :
    T.Current → T.Field → Prop
  nonlocalKernelHasPippardForm : T.Kernel → Prop
  fieldExpelledFromBulk : T.System → T.Field → Prop
  penetrationDepthCalculatedFor : T.System → Prop
  penetrationDepthAgreesWith : T.System → T.Dataset → Prop

  idealizedModelIn : T.Regime → Prop
  anisotropyNeglectedIn : T.Regime → Prop
  constantMatrixElementApproximationIn : T.Regime → Prop
  stateDependentInteractionRegionIncludedIn : T.Regime → Prop
  repulsiveInteractionOutsidePhononShellIncludedIn : T.Regime → Prop
  diagonalSelfEnergyShiftCalculatedFor : T.System → Prop
  higherOrderPhononInteractionsIncludedIn : T.Regime → Prop
  transportPropertiesCalculatedFor : T.System → Prop
  impurityCoherenceCorrectionCompletedFor : T.System → Prop
  paramagneticSusceptibilityCalculatedFor : T.System → Prop
  strongCouplingExactnessProvedFor : T.Hamiltonian → Prop
  variationalGroundStateExactnessProvedFor :
    T.State → T.Hamiltonian → Prop

namespace SuperconductivityFramework

variable {T : BCSTypes}

/-! ## Representation of the finite-temperature variational family -/

def ThermalGapFamilyRealizedAt (framework : SuperconductivityFramework T)
    (family : T.Temperature -> T.Gap) : Prop :=
  ∀ temperature, 0 < framework.temperatureValue temperature ->
    framework.temperatureValue temperature < framework.thermalData.temperatureCeiling ->
    framework.gapMagnitude (family temperature) = framework.thermalData.gap (framework.temperatureValue temperature)

/-- Every real temperature in the modeled window has a physical label. This
prevents a sparse set of represented temperatures from hiding the critical limit. -/
def ThermalTemperatureWindowRepresentedAt (framework : SuperconductivityFramework T) : Prop :=
  ∀ temperature : Real, 0 < temperature -> temperature < framework.thermalData.temperatureCeiling ->
    ∃ label, framework.temperatureValue label = temperature

def ThermalValueRepresentationAt (framework : SuperconductivityFramework T) : Prop :=
  framework.thermalData.boltzmannConstant = framework.boltzmannConstant ∧
    framework.thermalData.densityOfStates = framework.densityOfStatesAtFermiValue ∧
    framework.thermalData.attractiveCoupling = framework.pairingMatrixElementValue ∧
    framework.thermalData.phononCutoff = framework.phononEnergyScale framework.superconductingMetal ∧
    framework.thermalData.criticalTemperature = framework.temperatureValue framework.criticalTemperature ∧
    framework.gapMagnitude framework.zeroGap = 0 ∧
    framework.ThermalGapFamilyRealizedAt framework.temperatureDependentGap ∧
    framework.ThermalTemperatureWindowRepresentedAt

def ThermalFreeEnergyFamilyRealizedAt (framework : SuperconductivityFramework T) : Prop :=
  ∀ temperature, 0 < framework.temperatureValue temperature ->
    framework.temperatureValue temperature < framework.thermalData.temperatureCeiling ->
    framework.freeEnergyValue (framework.temperatureDependentPairedState temperature) temperature =
      framework.thermalData.freeEnergy (framework.temperatureValue temperature)
        (framework.thermalData.gap (framework.temperatureValue temperature)) ∧
    framework.freeEnergyValue (framework.temperatureDependentNormalState temperature) temperature =
      framework.thermalData.freeEnergy (framework.temperatureValue temperature) 0

/-- Minimization over the gap family reaches all admitted variational states
only with this lower-bound reduction. It is not exact many-body eigenstatehood. -/
def ThermalStateFamilyReductionAt (framework : SuperconductivityFramework T) : Prop :=
  framework.ThermalFreeEnergyFamilyRealizedAt ∧
    ∀ temperature, 0 < framework.temperatureValue temperature ->
      framework.temperatureValue temperature < framework.thermalData.temperatureCeiling ->
      framework.admissibleThermalStateAt (framework.temperatureDependentPairedState temperature) temperature ∧
      framework.admissibleThermalStateAt (framework.temperatureDependentNormalState temperature) temperature ∧
      ∀ state, framework.admissibleThermalStateAt state temperature ->
        ∃ gap, 0 <= gap ∧ framework.thermalData.freeEnergy (framework.temperatureValue temperature) gap <=
          framework.freeEnergyValue state temperature

def freeEnergyMinimizedBy (framework : SuperconductivityFramework T)
    (state : T.State) (temperature : T.Temperature) : Prop :=
  framework.admissibleThermalStateAt state temperature ∧
    ∀ competitor, framework.admissibleThermalStateAt competitor temperature ->
      framework.freeEnergyValue state temperature <= framework.freeEnergyValue competitor temperature

def positiveGapSolutionExistsBelow (framework : SuperconductivityFramework T)
    (gap : T.Gap) (temperature critical : T.Temperature) : Prop :=
  gap = framework.temperatureDependentGap temperature ∧
    framework.temperatureValue critical = framework.thermalData.criticalTemperature ∧
    0 < framework.temperatureValue temperature ∧
    framework.temperatureValue temperature < framework.temperatureValue critical ∧
    0 < framework.gapMagnitude gap ∧
    framework.gapMagnitude gap = framework.thermalData.gap (framework.temperatureValue temperature) ∧
    framework.thermalData.DividedGapEquationAt (framework.temperatureValue temperature) (framework.gapMagnitude gap)

def noPositiveGapSolutionAtOrAbove (framework : SuperconductivityFramework T)
    (temperature critical : T.Temperature) : Prop :=
  framework.temperatureValue critical = framework.thermalData.criticalTemperature ∧
    0 < framework.temperatureValue critical ∧
    framework.temperatureValue critical <= framework.temperatureValue temperature ∧
    framework.temperatureValue temperature < framework.thermalData.temperatureCeiling ∧
    ∀ gap, 0 < gap -> ¬framework.thermalData.DividedGapEquationAt (framework.temperatureValue temperature) gap

def gapVanishesAt (framework : SuperconductivityFramework T)
    (gap : T.Gap) (temperature : T.Temperature) : Prop :=
  framework.gapMagnitude gap = 0 ∧
    framework.gapMagnitude (framework.temperatureDependentGap temperature) = 0 ∧
    framework.thermalData.gap (framework.temperatureValue temperature) = 0

def gapFamilyClosesContinuouslyAt (framework : SuperconductivityFramework T)
    (family : T.Temperature -> T.Gap) (gap : T.Gap) (critical : T.Temperature) : Prop :=
  family = framework.temperatureDependentGap ∧
    framework.temperatureValue critical = framework.thermalData.criticalTemperature ∧
    framework.gapMagnitude gap = 0 ∧
    framework.ThermalTemperatureWindowRepresentedAt ∧ framework.ThermalGapFamilyRealizedAt family ∧
    Filter.Tendsto framework.thermalData.gap framework.thermalData.criticalApproach
      (nhds (framework.gapMagnitude gap))

def normalStateRecoveredAt (framework : SuperconductivityFramework T)
    (system : T.System) (temperature : T.Temperature) : Prop :=
  system = framework.normalMetal ∧ framework.ThermalValueRepresentationAt ∧
    framework.ThermalFreeEnergyFamilyRealizedAt ∧
    0 < framework.thermalData.criticalTemperature ∧
    framework.thermalData.criticalTemperature <= framework.temperatureValue temperature ∧
    framework.temperatureValue temperature < framework.thermalData.temperatureCeiling ∧
    framework.thermalData.gap (framework.temperatureValue temperature) = 0 ∧
    (∀ energy, framework.thermalData.electronOccupation (framework.temperatureValue temperature) energy
      (framework.thermalData.gap (framework.temperatureValue temperature)) =
        framework.thermalData.fermiOccupation (framework.temperatureValue temperature) energy) ∧
    framework.freeEnergyValue (framework.temperatureDependentPairedState temperature) temperature =
      framework.freeEnergyValue (framework.temperatureDependentNormalState temperature) temperature

def secondOrderTransitionAt (framework : SuperconductivityFramework T)
    (system : T.System) (temperature : T.Temperature) : Prop :=
  system = framework.superconductingMetal ∧ temperature = framework.criticalTemperature ∧
    framework.ThermalValueRepresentationAt ∧ framework.ThermalStateFamilyReductionAt ∧
    framework.thermalData.NonvacuousFiniteTemperatureTransitionAt

/-! ## Zero-temperature gap and excitation values -/

/-- Physical Review p. 1182, equation (2.40): after replacing the selected
pairing matrix element by its constant average inside the phonon shell, the
nonzero gap parameter is the phonon cutoff divided by the corresponding
hyperbolic sine. The paper's convention takes the attractive V entering
this equation to be positive. -/
def EquationTwoFortyGapSolutionFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.constantMatrixElementApproximationIn
      framework.weakCouplingRegime ∧
    framework.densityOfStatesAtFermiValueFor
        framework.superconductingMetal
          framework.densityOfStatesAtFermiValue ∧
      framework.pairingMatrixElementValueFor
          framework.netPairingInteraction
            framework.pairingMatrixElementValue ∧
        framework.phononEnergyScaleValueFor
            framework.superconductingMetal
              (framework.phononEnergyScale framework.superconductingMetal) ∧
          0 < framework.densityOfStatesAtFermiValue ∧
            0 < framework.pairingMatrixElementValue ∧
              0 < framework.phononEnergyScale framework.superconductingMetal ∧
                framework.gapMagnitude framework.zeroTemperatureGap =
                  framework.phononEnergyScale framework.superconductingMetal /
                    Real.sinh
                      (1 /
                        (framework.densityOfStatesAtFermiValue *
                          framework.pairingMatrixElementValue))

/-- Physical Review p. 1183, equation (2.50): the selected one-particle-like
excitation has the BCS square-root dispersion at its selected momentum. This
is kept distinct from the separate interpretation that the selected spectrum
is physically gapped. -/
def EquationTwoFiftyQuasiparticleDispersionFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.quasiparticleHasMomentum framework.selectedQuasiparticle
      framework.selectedQuasiparticleMomentum ∧
    framework.normalEnergyRelativeToFermiValueFor
        framework.selectedQuasiparticleMomentum framework.normalMetal
          (framework.normalEnergyRelativeToFermiValue
            framework.selectedQuasiparticleMomentum) ∧
      framework.quasiparticleEnergyValueFor
          framework.selectedQuasiparticle
            (framework.quasiparticleEnergyValue
              framework.selectedQuasiparticle) ∧
        framework.quasiparticleEnergyValue framework.selectedQuasiparticle =
          Real.sqrt
            ((framework.normalEnergyRelativeToFermiValue
                framework.selectedQuasiparticleMomentum) ^ 2 +
              (framework.gapMagnitude framework.zeroTemperatureGap) ^ 2)

/-- Physical Review p. 1183, equations (2.49)-(2.50): minimizing the
two-quasiparticle breakup energy at the Fermi surface gives the selected
pair-breaking threshold 2 epsilon_0. The generic pair-breaking predicate
below does not itself supply this value equality. -/
def EquationTwoFortyNinePairBreakingThresholdFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.pairBreakingThresholdEnergyValueFor
      framework.selectedPairBreakingExcitation
        (framework.pairBreakingThresholdEnergyValue
          framework.selectedPairBreakingExcitation) ∧
    0 < framework.gapMagnitude framework.zeroTemperatureGap ∧
      framework.pairBreakingThresholdEnergyValue
          framework.selectedPairBreakingExcitation =
        2 * framework.gapMagnitude framework.zeroTemperatureGap

/-- The reduced-model energy of the two independently selected normal-state
energy offsets in BCS equation (2.49), using the dispersion of (2.50). -/
noncomputable def pairExcitationEnergyValueAt
    (framework : SuperconductivityFramework T)
    (firstNormalEnergy secondNormalEnergy : Real) : Real :=
  Real.sqrt
      (firstNormalEnergy ^ 2 +
        (framework.gapMagnitude framework.zeroTemperatureGap) ^ 2) +
    Real.sqrt
      (secondNormalEnergy ^ 2 +
        (framework.gapMagnitude framework.zeroTemperatureGap) ^ 2)

/-- The selected pair-breaking threshold bounds every two-quasiparticle
energy in the reduced dispersion and is attained at the Fermi surface. -/
def PairBreakingThresholdIsAttainedMinimumAt
    (framework : SuperconductivityFramework T) : Prop :=
  (∀ firstNormalEnergy secondNormalEnergy : Real,
    framework.pairBreakingThresholdEnergyValue
        framework.selectedPairBreakingExcitation ≤
      framework.pairExcitationEnergyValueAt
        firstNormalEnergy secondNormalEnergy) ∧
    framework.pairBreakingThresholdEnergyValue
        framework.selectedPairBreakingExcitation =
      framework.pairExcitationEnergyValueAt 0 0

def WeakCouplingGapRatio
    (framework : SuperconductivityFramework T) : Prop :=
  2 * framework.gapMagnitude framework.zeroTemperatureGap =
    (7 / 2 : Real) * framework.boltzmannConstant *
      framework.temperatureValue framework.criticalTemperature

def TransitionTemperatureHasIsotopeScaling
    (framework : SuperconductivityFramework T) : Prop :=
  framework.isotopeMass framework.referenceIsotopeMetal *
      (framework.criticalTemperatureValueFor
        framework.referenceIsotopeMetal) ^ 2 =
    framework.isotopeMass framework.comparisonIsotopeMetal *
      (framework.criticalTemperatureValueFor
        framework.comparisonIsotopeMetal) ^ 2

def PhononScaleHasInverseSquareRootMassScalingBetween
    (framework : SuperconductivityFramework T) : Prop :=
  0 < framework.isotopeMass framework.referenceIsotopeMetal ∧
    0 < framework.isotopeMass framework.comparisonIsotopeMetal ∧
      0 < framework.phononEnergyScale framework.referenceIsotopeMetal ∧
        0 < framework.phononEnergyScale framework.comparisonIsotopeMetal ∧
          framework.isotopeMass framework.referenceIsotopeMetal *
              (framework.phononEnergyScale
                framework.referenceIsotopeMetal) ^ 2 =
            framework.isotopeMass framework.comparisonIsotopeMetal *
              (framework.phononEnergyScale
                framework.comparisonIsotopeMetal) ^ 2

def ElectronicPairingFactorFixedAcrossIsotopes
    (framework : SuperconductivityFramework T) : Prop :=
  framework.electronicPairingFactor framework.referenceIsotopeMetal =
    framework.electronicPairingFactor framework.comparisonIsotopeMetal

def IsotopeScalingSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.PhononScaleHasInverseSquareRootMassScalingBetween ∧
    framework.ElectronicPairingFactorFixedAcrossIsotopes

/--
BCS equation (3.29) makes the transition temperature proportional to the
phonon scale only while the electronic exponential factor is held fixed.
The paper calls the resulting mass scaling consistent with the isotope
effect; it is not an unconditional relation between arbitrary metals.
-/
def ConditionalTransitionTemperatureHasIsotopeScaling
    (framework : SuperconductivityFramework T) : Prop :=
  framework.IsotopeScalingSetup →
    framework.TransitionTemperatureHasIsotopeScaling

def CriticalFieldFromFreeEnergyDifference
    (framework : SuperconductivityFramework T) : Prop :=
  (framework.criticalFieldMagnitude framework.superconductingMetal
      framework.zeroTemperature) ^ 2 =
    8 * Real.pi *
      (framework.freeEnergyValue framework.normalFermiSea
          framework.zeroTemperature -
        framework.freeEnergyValue framework.pairedGroundState
          framework.zeroTemperature)

def SpecificHeatJumpRatio
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ThermalValueRepresentationAt ∧ 0 <= framework.specificHeatJumpRatioError ∧
    0 < framework.specificHeatValue framework.normalMetal framework.criticalTemperature ∧
    framework.specificHeatValue framework.normalMetal framework.criticalTemperature =
      framework.thermalData.normalHeat framework.thermalData.criticalTemperature ∧
    Filter.Tendsto framework.thermalData.pairedHeat framework.thermalData.criticalApproach
      (nhds (framework.specificHeatValue framework.superconductingMetal framework.criticalTemperature)) ∧
    |(framework.specificHeatValue framework.superconductingMetal framework.criticalTemperature -
        framework.specificHeatValue framework.normalMetal framework.criticalTemperature) /
      framework.specificHeatValue framework.normalMetal framework.criticalTemperature - (38 / 25 : Real)| <=
        framework.specificHeatJumpRatioError

def ActivatedLowTemperatureSpecificHeat
    (framework : SuperconductivityFramework T) : Prop :=
  framework.specificHeatValue framework.superconductingMetal
      framework.selectedLowTemperature =
    framework.lowTemperatureSpecificHeatPrefactor *
      Real.exp
        (-framework.gapMagnitude framework.zeroTemperatureGap /
          (framework.boltzmannConstant *
            framework.temperatureValue framework.selectedLowTemperature))

/--
BCS equation (3.31) is a left-sided leading profile, with a separate budget
for the printed coefficient 3.2. It is not an exact value at an arbitrary
temperature labeled "near critical."
-/
def CriticalGapSquareRootAsymptotic
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ThermalValueRepresentationAt ∧
    framework.thermalData.HasSquareRootLeadingProfile ∧
    framework.thermalData.PrintedGapCoefficientControlledAt

def toSelfConsistentSpectralGapContext
    (framework : SuperconductivityFramework T) :
    SelfConsistentSpectralGapContext
      T.State T.Regime T.Gap T.Excitation T.Spectrum where
  selectedDescription := framework.pairedGroundState
  selectedGap := framework.zeroTemperatureGap
  selectedExcitation := framework.selectedQuasiparticle
  selectedSpectrum := framework.superconductingSpectrum
  selectedRegime := framework.weakCouplingRegime
  validity := { validAt := framework.descriptionValidIn }
  selfConsistencyProblem := framework.gapEquationProblemFor
  nontrivialSolutionAt := framework.nontrivialGapSolutionAt
  excitationInSpectrum := framework.excitationInSpectrum
  finiteGap := framework.finitePositiveGap
  spectrumGappedBy := framework.spectrumGappedBy

def selfConsistentSpectralGapModel
    (framework : SuperconductivityFramework T) :
    SelfConsistentSpectralGapModel
      T.State T.Regime T.Gap T.Excitation T.Spectrum :=
  framework.toSelfConsistentSpectralGapContext.calculationModel

theorem self_consistent_spectral_gap_model_retains_paper_semantics
    (framework : SuperconductivityFramework T) :
    framework.toSelfConsistentSpectralGapContext
      |>.SelectedSelfConsistentSpectralGapSemanticsAt
        framework.selfConsistentSpectralGapModel :=
  rfl

def ZeroTemperatureGapLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.descriptionValidIn framework.pairedGroundState
      framework.weakCouplingRegime ∧
    framework.temperatureRepresentsRegime framework.zeroTemperature
        framework.zeroTemperatureRegime ∧
      framework.gapEquationProblemFor framework.pairedGroundState
          framework.zeroTemperatureGap framework.weakCouplingRegime ∧
        framework.excitationInSpectrum framework.selectedQuasiparticle
          framework.superconductingSpectrum

def ZeroTemperatureGapSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ZeroTemperatureGapLocalSetup ∧
    framework.pairedStateEnergyLowerThanNormal
      framework.pairedGroundState framework.normalFermiSea

/--
Interpret the selected paired-state gap setup as a model used by the paper's
weak-coupling superconducting theory and representing the superconducting
metal. Model use retains the unsolved zero-temperature setup; the adapter
transfers only excitation-spectrum membership, finiteness, and spectral-gap
claims once the separate calculation establishes them.

Primary-source anchors: Physical Review pp. 1182-1183, especially equations
(2.40), (2.47)-(2.55), for the nonzero self-consistent solution and the
separate excitation-spectrum calculation.
-/
def toSelfConsistentSpectralGapInterpretation
    (framework : SuperconductivityFramework T) :
    SelfConsistentSpectralGapInterpretation
      BCSGapTheory T.System T.State T.Regime T.Gap T.Excitation T.Spectrum where
  theoryUsesGapModel := fun theory model =>
    theory = .weakCouplingPairedState ∧
      model = framework.selfConsistentSpectralGapModel ∧
        framework.ZeroTemperatureGapSetup
  gapModelRepresentsWorld := fun model world =>
    world = framework.superconductingMetal ∧
      model = framework.selfConsistentSpectralGapModel ∧
        framework.systemDescribedBy
          world framework.pairedGroundState ∧
          framework.ZeroTemperatureGapSetup
  theoryClaim := fun _ model claim =>
    framework.toSelfConsistentSpectralGapContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSelfConsistentSpectralGapContext.ClaimHoldsAt model claim

/--
The common transverse-response view of the BCS calculation. The Pippard
kernel and penetration-depth comparison remain paper-local.
-/
def toTransverseMeissnerScreeningContext
    (framework : SuperconductivityFramework T) :
    TransverseMeissnerScreeningContext
      T.State T.System T.Response T.Current T.Field T.Regime where
  selectedDescription := framework.pairedGroundState
  selectedSystem := framework.superconductingMetal
  selectedResponse := framework.electromagneticResponse
  selectedCurrent := framework.inducedCurrent
  selectedField := framework.transverseVectorPotential
  selectedRegime := framework.linearResponseRegime
  validity := { validAt := framework.descriptionValidIn }
  staticTransverseFieldAt := fun field regime =>
    framework.fieldStaticIn field regime ∧
      framework.fieldTransverseIn field regime
  linearResponseSetupAt :=
    fun description system response current field regime =>
      description = framework.pairedGroundState ∧
        system = framework.superconductingMetal ∧
          response = framework.electromagneticResponse ∧
            current = framework.inducedCurrent ∧
              field = framework.transverseVectorPotential ∧
                regime = framework.linearResponseRegime ∧
                  framework.linearResponseCalculationAt response regime ∧
                    framework.currentDecomposesInto current
                      framework.paramagneticCurrent
                        framework.diamagneticCurrent
  inducedCurrentCalculatedAt := fun response current field regime =>
    response = framework.electromagneticResponse ∧
      current = framework.inducedCurrent ∧
        field = framework.transverseVectorPotential ∧
          regime = framework.linearResponseRegime ∧
            framework.inducedCurrentFunctionalOf
              current field framework.pippardKernel
  longWavelengthCurrentOpposesFieldAt := fun current field regime =>
    current = framework.inducedCurrent ∧
      field = framework.transverseVectorPotential ∧
        regime = framework.linearResponseRegime ∧
          framework.longWavelengthCurrentOpposesField current field
  bulkFieldExcludedAt := fun system field regime =>
    system = framework.superconductingMetal ∧
      field = framework.transverseVectorPotential ∧
        regime = framework.linearResponseRegime ∧
          framework.fieldExpelledFromBulk system field

def meissnerScreeningModel
    (framework : SuperconductivityFramework T) :
    TransverseMeissnerScreeningModel
      T.State T.System T.Response T.Current T.Field T.Regime :=
  framework.toTransverseMeissnerScreeningContext.selectedModel

theorem meissner_screening_model_retains_paper_semantics
    (framework : SuperconductivityFramework T) :
    framework.toTransverseMeissnerScreeningContext
      |>.SelectedTransverseMeissnerScreeningSemanticsAt
        framework.meissnerScreeningModel :=
  rfl

def toTransverseMeissnerScreeningInterpretation
    (framework : SuperconductivityFramework T) :
    TransverseMeissnerScreeningInterpretation
      BCSMeissnerTheory T.System
      T.State T.System T.Response T.Current T.Field T.Regime where
  theoryUsesScreeningModel := fun theory model =>
    theory = .weakCouplingElectrodynamics ∧
      model = framework.meissnerScreeningModel
  screeningModelRepresentsWorld := fun model world =>
    world = framework.superconductingMetal ∧
      model = framework.meissnerScreeningModel ∧
        framework.systemDescribedBy world framework.pairedGroundState
  theoryClaim := fun _ model claim =>
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningClaimHoldsAt model claim

def AttractivePairingSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.virtualPhononExchangeAttractive
      framework.netPairingInteraction ∧
    framework.screenedCoulombRepulsionIncluded
        framework.netPairingInteraction ∧
      framework.pairHasOppositeMomentum
          framework.oppositeMomentumSpinPair ∧
        framework.pairHasOppositeSpin framework.oppositeMomentumSpinPair ∧
          framework.pairHasZeroNetMomentum
            framework.oppositeMomentumSpinPair

def EffectiveAttractionCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.AttractivePairingSetup →
    framework.attractionDominatesRepulsionInPhononShell
        framework.netPairingInteraction ∧
      framework.netAttractivePairInteraction
          framework.netPairingInteraction ∧
        framework.reducedHamiltonianRetainsPairTransitions
          framework.reducedPairHamiltonian
            framework.oppositeMomentumSpinPair
              framework.netPairingInteraction

def SelectedPairChannelResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.attractionDominatesRepulsionInPhononShell
      framework.netPairingInteraction ∧
    framework.netAttractivePairInteraction
        framework.netPairingInteraction ∧
      framework.reducedHamiltonianRetainsPairTransitions
          framework.reducedPairHamiltonian
            framework.oppositeMomentumSpinPair
              framework.netPairingInteraction ∧
        framework.pairHasOppositeMomentum
            framework.oppositeMomentumSpinPair ∧
          framework.pairHasOppositeSpin
              framework.oppositeMomentumSpinPair ∧
            framework.pairHasZeroNetMomentum
              framework.oppositeMomentumSpinPair

theorem phonon_exchange_and_screening_select_net_attractive_pair_channel
    (framework : SuperconductivityFramework T)
    (setup : framework.AttractivePairingSetup)
    (calculation : framework.EffectiveAttractionCalculation) :
    framework.SelectedPairChannelResult := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, result.2.2, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2⟩

def PairedGroundStateLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.systemDescribedBy framework.superconductingMetal
      framework.pairedGroundState ∧
    framework.linearCombinationOfPairConfigurations
        framework.pairedGroundState framework.oppositeMomentumSpinPair ∧
      framework.fixedParticleNumberState framework.pairedGroundState ∧
        framework.totalSpinZeroState framework.pairedGroundState ∧
          framework.variationalCandidateFor framework.pairedGroundState
            framework.reducedPairHamiltonian

def PairedGroundStateSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.PairedGroundStateLocalSetup ∧
    framework.SelectedPairChannelResult

def VariationalGroundStateCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.PairedGroundStateSetup →
    framework.pairedStateEnergyLowerThanNormal
        framework.pairedGroundState framework.normalFermiSea ∧
      framework.stateEnergy framework.pairedGroundState <
        framework.stateEnergy framework.normalFermiSea ∧
        framework.coherentPairingCondensationEnergyCalculated
          framework.pairedGroundState ∧
          ¬framework.generatedAtFinitePerturbativeOrder
            framework.pairedGroundState

theorem coherent_variational_pairing_lowers_ground_state_energy
    (framework : SuperconductivityFramework T)
    (setup : framework.PairedGroundStateSetup)
    (calculation : framework.VariationalGroundStateCalculation) :
    framework.SelectedPairChannelResult ∧
      framework.linearCombinationOfPairConfigurations
          framework.pairedGroundState framework.oppositeMomentumSpinPair ∧
        framework.fixedParticleNumberState framework.pairedGroundState ∧
          framework.totalSpinZeroState framework.pairedGroundState ∧
            framework.pairedStateEnergyLowerThanNormal
                framework.pairedGroundState framework.normalFermiSea ∧
              framework.stateEnergy framework.pairedGroundState <
                framework.stateEnergy framework.normalFermiSea ∧
                framework.coherentPairingCondensationEnergyCalculated
                  framework.pairedGroundState ∧
                  ¬framework.generatedAtFinitePerturbativeOrder
                    framework.pairedGroundState := by
  have result := calculation setup
  exact
    ⟨setup.2, setup.1.2.1, setup.1.2.2.1, setup.1.2.2.2.1,
      result.1, result.2.1, result.2.2.1, result.2.2.2⟩

theorem coherent_paired_state_retains_selected_pair_channel
    (framework : SuperconductivityFramework T)
    (result :
      framework.SelectedPairChannelResult ∧
        framework.linearCombinationOfPairConfigurations
            framework.pairedGroundState framework.oppositeMomentumSpinPair ∧
          framework.fixedParticleNumberState framework.pairedGroundState ∧
            framework.totalSpinZeroState framework.pairedGroundState ∧
              framework.pairedStateEnergyLowerThanNormal
                  framework.pairedGroundState framework.normalFermiSea ∧
                framework.stateEnergy framework.pairedGroundState <
                  framework.stateEnergy framework.normalFermiSea ∧
                  framework.coherentPairingCondensationEnergyCalculated
                    framework.pairedGroundState ∧
                    ¬framework.generatedAtFinitePerturbativeOrder
                      framework.pairedGroundState) :
    framework.SelectedPairChannelResult :=
  result.1

/-!
## Qualified persistent-current argument

BCS's introduction gives a separate qualitative argument for metastable
current-carrying states. A common nonzero pair momentum fixes the current;
ordinary one-electron scattering does not change that common momentum, while
changing it requires a collective rearrangement. The paper then *presumes*
such rearrangements are extremely rare. The final predicate therefore records
an expectation of persistent current, not a completed transport calculation.
-/

def PersistentCurrentLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.systemDescribedBy framework.superconductingMetal
      framework.currentCarryingPairedState ∧
    framework.linearCombinationOfPairConfigurations
        framework.currentCarryingPairedState framework.currentCarryingPair ∧
      framework.fixedParticleNumberState
          framework.currentCarryingPairedState ∧
        framework.totalSpinZeroState framework.currentCarryingPairedState ∧
          framework.pairHasOppositeSpin framework.currentCarryingPair ∧
            framework.pairHasNetMomentum framework.currentCarryingPair
                framework.selectedPersistentPairMomentum ∧
              framework.pairMomentumNonzero
                  framework.selectedPersistentPairMomentum ∧
                framework.allVirtualPairsShareMomentum
                  framework.currentCarryingPairedState
                    framework.selectedPersistentPairMomentum

def PersistentCurrentSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.PersistentCurrentLocalSetup ∧
    framework.SelectedPairChannelResult

def PersistentCurrentBarrierResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.freeEnergyLocallyMinimizedAtPairMomentum
      framework.currentCarryingPairedState
        framework.selectedPersistentPairMomentum ∧
    framework.currentDeterminedByPairMomentum framework.persistentCurrent
        framework.selectedPersistentPairMomentum ∧
      framework.singleElectronScatteringPreservesPairMomentum
          framework.currentCarryingPairedState
            framework.selectedPersistentPairMomentum ∧
        framework.changingPairMomentumRequiresMacroscopicRearrangement
          framework.currentCarryingPairedState
            framework.selectedPersistentPairMomentum

def PersistentCurrentCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.PersistentCurrentSetup → framework.PersistentCurrentBarrierResult

def MacroscopicRearrangementRarityAssumption
    (framework : SuperconductivityFramework T) : Prop :=
  framework.macroscopicRearrangementPresumedRare
    framework.currentCarryingPairedState
      framework.selectedPersistentPairMomentum

def PersistentCurrentInterpretationBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.changingPairMomentumRequiresMacroscopicRearrangement
      framework.currentCarryingPairedState
        framework.selectedPersistentPairMomentum →
    framework.MacroscopicRearrangementRarityAssumption →
      framework.metastableCurrentState framework.currentCarryingPairedState
          framework.persistentCurrent ∧
        framework.persistentCurrentExpectedFor
          framework.currentCarryingPairedState framework.persistentCurrent

def QualifiedPersistentCurrentResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.PersistentCurrentBarrierResult ∧
    framework.MacroscopicRearrangementRarityAssumption ∧
      framework.metastableCurrentState framework.currentCarryingPairedState
          framework.persistentCurrent ∧
        framework.persistentCurrentExpectedFor
          framework.currentCarryingPairedState framework.persistentCurrent

theorem common_pair_momentum_yields_qualified_persistent_current
    (framework : SuperconductivityFramework T)
    (setup : framework.PersistentCurrentSetup)
    (calculation : framework.PersistentCurrentCalculation)
    (rarity : framework.MacroscopicRearrangementRarityAssumption)
    (interpretation : framework.PersistentCurrentInterpretationBridge) :
    framework.QualifiedPersistentCurrentResult := by
  have barrier := calculation setup
  have persistence := interpretation barrier.2.2.2 rarity
  exact ⟨barrier, rarity, persistence⟩

theorem persistent_current_calculation_establishes_barrier
    (framework : SuperconductivityFramework T)
    (setup : framework.PersistentCurrentSetup)
    (calculation : framework.PersistentCurrentCalculation) :
    framework.PersistentCurrentBarrierResult :=
  calculation setup

theorem barrier_rarity_and_bridge_establish_qualified_persistent_current
    (framework : SuperconductivityFramework T)
    (barrier : framework.PersistentCurrentBarrierResult)
    (rarity : framework.MacroscopicRearrangementRarityAssumption)
    (interpretation : framework.PersistentCurrentInterpretationBridge) :
    framework.QualifiedPersistentCurrentResult := by
  have persistence := interpretation barrier.2.2.2 rarity
  exact ⟨barrier, rarity, persistence⟩

def ZeroTemperatureGapCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ZeroTemperatureGapSetup →
    framework.nontrivialGapSolutionAt framework.pairedGroundState
        framework.zeroTemperatureGap framework.weakCouplingRegime ∧
      framework.EquationTwoFortyGapSolutionFormulaAt ∧
        framework.quasiparticleDispersionDerived
            framework.selectedQuasiparticle framework.zeroTemperatureGap
              framework.weakCouplingRegime ∧
          framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt ∧
            framework.pairBreakingThresholdEqualsTwiceGap
              framework.selectedPairBreakingExcitation
                framework.zeroTemperatureGap ∧
              framework.EquationTwoFortyNinePairBreakingThresholdFormulaAt

def GapInterpretationBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.nontrivialGapSolutionAt framework.pairedGroundState
      framework.zeroTemperatureGap framework.weakCouplingRegime →
    framework.finitePositiveGap framework.zeroTemperatureGap ∧
      framework.spectrumGappedBy framework.superconductingSpectrum
        framework.zeroTemperatureGap

theorem zero_temperature_calculation_establishes_gap_solution
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation) :
    framework.nontrivialGapSolutionAt framework.pairedGroundState
      framework.zeroTemperatureGap framework.weakCouplingRegime :=
  (calculation setup).1

/-- The selected zero-temperature calculation retains BCS equation (2.40),
rather than only a named nontrivial-gap output. -/
theorem zero_temperature_calculation_retains_equation_two_forty_formula
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation) :
    framework.EquationTwoFortyGapSolutionFormulaAt :=
  (calculation setup).2.1

/-- The selected zero-temperature calculation retains BCS equation (2.50),
rather than only a named quasiparticle-dispersion predicate. -/
theorem zero_temperature_calculation_retains_equation_two_fifty_formula
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation) :
    framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt :=
  (calculation setup).2.2.2.1

/-- The selected zero-temperature calculation separately retains the
pair-breaking threshold value from equations (2.49)-(2.50). -/
theorem zero_temperature_calculation_retains_equation_two_forty_nine_threshold
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation) :
    framework.EquationTwoFortyNinePairBreakingThresholdFormulaAt :=
  (calculation setup).2.2.2.2.2

/-- The attractive constant-matrix-element gap formula itself proves a
strictly positive gap; positivity is not supplied by a named gap predicate. -/
theorem equation_two_forty_implies_strictly_positive_gap
    (framework : SuperconductivityFramework T)
    (formula : framework.EquationTwoFortyGapSolutionFormulaAt) :
    0 < framework.gapMagnitude framework.zeroTemperatureGap := by
  rcases formula with
    ⟨_approximation, _densityAssignment, _pairingAssignment,
      _cutoffAssignment, densityPositive, pairingPositive,
        cutoffPositive, gapValue⟩
  have inversePositive :
      0 < 1 /
        (framework.densityOfStatesAtFermiValue *
          framework.pairingMatrixElementValue) :=
    (one_div_pos).2 (mul_pos densityPositive pairingPositive)
  have exponentialOrder :
      Real.exp
          (-(1 /
            (framework.densityOfStatesAtFermiValue *
              framework.pairingMatrixElementValue))) <
        Real.exp
          (1 /
            (framework.densityOfStatesAtFermiValue *
              framework.pairingMatrixElementValue)) := by
    apply Real.exp_lt_exp.2
    linarith
  have denominatorPositive :
      0 < Real.sinh
        (1 /
          (framework.densityOfStatesAtFermiValue *
            framework.pairingMatrixElementValue)) := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.2 exponentialOrder) (by norm_num)
  rw [gapValue]
  exact div_pos cutoffPositive denominatorPositive

/-- BCS's square-root dispersion excludes one-quasiparticle energies below
the selected gap for every represented normal-state energy offset. -/
theorem equation_two_fifty_bounds_selected_quasiparticle_energy_by_gap
    (framework : SuperconductivityFramework T)
    (formula : framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt) :
    framework.gapMagnitude framework.zeroTemperatureGap ≤
      framework.quasiparticleEnergyValue framework.selectedQuasiparticle := by
  rcases formula with
    ⟨_momentum, _normalAssignment, _energyAssignment, dispersion⟩
  rw [dispersion]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg
    (framework.normalEnergyRelativeToFermiValue
      framework.selectedQuasiparticleMomentum)]

/-- Equations (2.40), (2.49), and (2.50) imply a positive selected gap,
exclude subgap quasiparticles, and make twice the gap the attained minimum
two-particle excitation energy at the Fermi surface. -/
theorem zero_temperature_formulas_establish_attained_pair_breaking_minimum
    (framework : SuperconductivityFramework T)
    (gapFormula : framework.EquationTwoFortyGapSolutionFormulaAt)
    (dispersionFormula :
      framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt)
    (thresholdFormula :
      framework.EquationTwoFortyNinePairBreakingThresholdFormulaAt) :
    0 < framework.gapMagnitude framework.zeroTemperatureGap ∧
      framework.gapMagnitude framework.zeroTemperatureGap ≤
          framework.quasiparticleEnergyValue framework.selectedQuasiparticle ∧
        0 < framework.pairBreakingThresholdEnergyValue
            framework.selectedPairBreakingExcitation ∧
          framework.PairBreakingThresholdIsAttainedMinimumAt := by
  have gapPositive :=
    framework.equation_two_forty_implies_strictly_positive_gap gapFormula
  have quasiparticleBound :=
    framework.equation_two_fifty_bounds_selected_quasiparticle_energy_by_gap
      dispersionFormula
  rcases thresholdFormula with
    ⟨_thresholdAssignment, _thresholdGapPositive, thresholdValue⟩
  have thresholdPositive :
      0 < framework.pairBreakingThresholdEnergyValue
        framework.selectedPairBreakingExcitation := by
    rw [thresholdValue]
    positivity
  have thresholdMinimum : framework.PairBreakingThresholdIsAttainedMinimumAt := by
    constructor
    · intro firstNormalEnergy secondNormalEnergy
      have firstBound :
          framework.gapMagnitude framework.zeroTemperatureGap ≤
            Real.sqrt
              (firstNormalEnergy ^ 2 +
                (framework.gapMagnitude framework.zeroTemperatureGap) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg firstNormalEnergy]
      have secondBound :
          framework.gapMagnitude framework.zeroTemperatureGap ≤
            Real.sqrt
              (secondNormalEnergy ^ 2 +
                (framework.gapMagnitude framework.zeroTemperatureGap) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg secondNormalEnergy]
      rw [thresholdValue]
      change
        2 * framework.gapMagnitude framework.zeroTemperatureGap ≤
          Real.sqrt
              (firstNormalEnergy ^ 2 +
                (framework.gapMagnitude framework.zeroTemperatureGap) ^ 2) +
            Real.sqrt
              (secondNormalEnergy ^ 2 +
                (framework.gapMagnitude framework.zeroTemperatureGap) ^ 2)
      linarith
    · rw [thresholdValue]
      simp [pairExcitationEnergyValueAt, Real.sqrt_sq_eq_abs,
        abs_of_pos gapPositive]
      ring
  exact ⟨gapPositive, quasiparticleBound, thresholdPositive, thresholdMinimum⟩

/-- The original zero-temperature calculation deductively realizes the
positive spectral gap and its attained two-quasiparticle minimum. -/
theorem zero_temperature_calculation_derives_attained_pair_breaking_minimum
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation) :
    0 < framework.gapMagnitude framework.zeroTemperatureGap ∧
      framework.gapMagnitude framework.zeroTemperatureGap ≤
          framework.quasiparticleEnergyValue framework.selectedQuasiparticle ∧
        0 < framework.pairBreakingThresholdEnergyValue
            framework.selectedPairBreakingExcitation ∧
          framework.PairBreakingThresholdIsAttainedMinimumAt :=
  framework.zero_temperature_formulas_establish_attained_pair_breaking_minimum
    (framework.zero_temperature_calculation_retains_equation_two_forty_formula
      setup calculation)
    (framework.zero_temperature_calculation_retains_equation_two_fifty_formula
      setup calculation)
    (framework
      |>.zero_temperature_calculation_retains_equation_two_forty_nine_threshold
        setup calculation)

/-- Exact raw premises realizing BCS's typed selected-gap derivation. -/
def BCSSelfConsistentSpectralGapDerivationObtains
    (framework : SuperconductivityFramework T) :
    BCSSelfConsistentSpectralGapDerivation → Prop
  | .coherentVariationalPairingGapAndPairBreakingSpectrum =>
      framework.ZeroTemperatureGapSetup ∧
        framework.ZeroTemperatureGapCalculation ∧
          framework.GapInterpretationBridge

theorem zero_temperature_gap_setup_realizes_shared_setup
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup) :
    framework.toSelfConsistentSpectralGapContext.GapEquationSetupAt
      framework.selfConsistentSpectralGapModel :=
  ⟨setup.1.1, setup.1.2.2.1⟩

def SharedSelfConsistentSpectralGapSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.toSelfConsistentSpectralGapContext
    |>.SelectedSelfConsistentSpectralGapSetupAt
      framework.selfConsistentSpectralGapModel

theorem zero_temperature_inputs_select_shared_spectral_gap_setup
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup) :
    framework.SharedSelfConsistentSpectralGapSetup :=
  ⟨framework.self_consistent_spectral_gap_model_retains_paper_semantics,
    framework.zero_temperature_gap_setup_realizes_shared_setup setup⟩

theorem variational_gap_calculation_realizes_shared_solution
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation) :
    framework.toSelfConsistentSpectralGapContext.GapSolutionCalculationAt
      framework.selfConsistentSpectralGapModel := by
  intro _
  exact (calculation setup).1

theorem gap_interpretation_realizes_shared_spectral_bridge
    (framework : SuperconductivityFramework T)
    (excitationInSpectrum :
      framework.excitationInSpectrum framework.selectedQuasiparticle
        framework.superconductingSpectrum)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext.SpectralGapBridgeAt
      framework.selfConsistentSpectralGapModel := by
  intro solution
  have spectral := interpretation solution
  exact ⟨excitationInSpectrum, spectral⟩

theorem zero_temperature_inputs_make_shared_gap_route_applicable
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.GapRouteApplicableAt
        framework.selfConsistentSpectralGapModel :=
  framework.toSelfConsistentSpectralGapContext
    |>.setup_calculation_and_bridge_make_gap_route_applicable
      framework.self_consistent_spectral_gap_model_retains_paper_semantics
      (framework.zero_temperature_gap_setup_realizes_shared_setup setup)
      (framework.variational_gap_calculation_realizes_shared_solution
        setup calculation)
      (framework.gap_interpretation_realizes_shared_spectral_bridge
        setup.1.2.2.2 interpretation)

/--
BCS's weak-coupling zero-temperature gap equation and its separate
quasiparticle-spectrum interpretation realize the shared structural
explanation. The theorem consumes the complete calculation route directly;
it does not identify pairing with another paper's self-consistency mechanism
or claim that every excitation sector is gapped.
-/
theorem zero_temperature_gap_route_realizes_structural_self_consistent_spectral_gap_explanation
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.RouteStructuralSelfConsistentSpectralGapExplanationAt
        framework.selfConsistentSpectralGapModel :=
  framework.toSelfConsistentSpectralGapContext
    |>.applicable_route_realizes_structural_self_consistent_spectral_gap_explanation
      (framework.zero_temperature_inputs_make_shared_gap_route_applicable
        setup calculation interpretation)

/--
BCS's raw variational pairing premises realize a source-sensitive explanation
with a token distinct from Nambu's anomalous-self-energy derivation.
-/
theorem
    zero_temperature_gap_route_realizes_source_structural_self_consistent_spectral_gap_explanation
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.SourceStructuralSelfConsistentSpectralGapExplanationAt
        framework.selfConsistentSpectralGapModel
          .coherentVariationalPairingGapAndPairBreakingSpectrum
            framework.BCSSelfConsistentSpectralGapDerivationObtains := by
  have route :=
    framework.zero_temperature_inputs_make_shared_gap_route_applicable
      setup calculation interpretation
  exact
    framework.toSelfConsistentSpectralGapContext
      |>.source_derivation_and_applicable_route_realize_source_structural_self_consistent_spectral_gap_explanation
        .coherentVariationalPairingGapAndPairBreakingSpectrum
          framework.BCSSelfConsistentSpectralGapDerivationObtains
            ⟨setup, calculation, interpretation⟩ route

theorem zero_temperature_solution_realizes_shared_spectral_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.EstablishedSelfConsistentSpectralGapAt
        framework.selfConsistentSpectralGapModel := by
  have selectedSetup :=
    framework.zero_temperature_inputs_select_shared_spectral_gap_setup setup
  have result := calculation setup
  have spectral := interpretation result.1
  exact
    ⟨selectedSetup.1, selectedSetup.2.1, selectedSetup.2.2, result.1,
      setup.1.2.2.2, spectral.1, spectral.2⟩

/--
The nonzero weak-coupling solution on p. 1182 and the quasiparticle and
pair-breaking spectrum on p. 1183 directly exhibit the inhabited shared gap
at the same paired state, gap, selected excitation spectrum, and regime. This
does not assert a gap for every possible spin sector.
-/
theorem zero_temperature_solution_exhibits_nonvacuous_shared_spectral_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.selfConsistentSpectralGapModel
      |>.NonvacuousSelfConsistentSpectralGapAt :=
  (framework.zero_temperature_solution_realizes_shared_spectral_gap
    setup calculation interpretation).2

theorem established_zero_temperature_gap_realizes_every_selected_shared_claim
    (framework : SuperconductivityFramework T)
    (established :
      framework.toSelfConsistentSpectralGapContext
        |>.EstablishedSelfConsistentSpectralGapAt
          framework.selfConsistentSpectralGapModel) :
    ∀ claim,
      framework.toSelfConsistentSpectralGapContext
        |>.ClaimHoldsAt framework.selfConsistentSpectralGapModel claim :=
  framework.toSelfConsistentSpectralGapContext
    |>.established_gap_realizes_every_selected_shared_claim established

/--
Ground the BCS gap model from the selected zero-temperature setup and the
paper-local statement that the paired state describes the metal. This theorem
does not use the variational gap calculation or the spectral-gap bridge.
-/
theorem zero_temperature_gap_model_inputs_establish_theory_model_grounding
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (represented :
      framework.systemDescribedBy
        framework.superconductingMetal framework.pairedGroundState) :
    framework.toSelfConsistentSpectralGapContext
      |>.TheoryModelGroundingAt
        framework.toSelfConsistentSpectralGapInterpretation
        .weakCouplingPairedState
        framework.superconductingMetal
        framework.selfConsistentSpectralGapModel := by
  apply
    framework.toSelfConsistentSpectralGapContext
      |>.theory_model_inputs_establish_grounding
        framework.toSelfConsistentSpectralGapInterpretation
  · exact
      framework.zero_temperature_inputs_select_shared_spectral_gap_setup setup
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, represented, setup⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem zero_temperature_solution_establishes_theory_model_grounded_gap
    (framework : SuperconductivityFramework T)
    (represented :
      framework.systemDescribedBy
        framework.superconductingMetal framework.pairedGroundState)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.TheoryModelGroundedSelfConsistentSpectralGapAt
        framework.toSelfConsistentSpectralGapInterpretation
        .weakCouplingPairedState
        framework.superconductingMetal
        framework.selfConsistentSpectralGapModel := by
  have established :=
    framework.zero_temperature_solution_realizes_shared_spectral_gap
      setup calculation interpretation
  exact
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_and_grounding_establish_theory_model_grounded_gap
        established
        (framework
          |>.zero_temperature_gap_model_inputs_establish_theory_model_grounding
            setup represented)

theorem grounded_zero_temperature_gap_transfers_every_selected_shared_claim
    (framework : SuperconductivityFramework T)
    (represented :
      framework.systemDescribedBy
        framework.superconductingMetal framework.pairedGroundState)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    ∀ claim,
      (framework.toSelfConsistentSpectralGapContext
        |>.toTheoryModelContext
          framework.toSelfConsistentSpectralGapInterpretation
        |>.theoryEntails
          (SelfConsistentSpectralGapContext.selfConsistentSpectralGapTheoryAt
            BCSGapTheory.weakCouplingPairedState
            framework.selfConsistentSpectralGapModel)
          claim ()) ∧
        (framework.toSelfConsistentSpectralGapContext
          |>.toTheoryModelContext
            framework.toSelfConsistentSpectralGapInterpretation
          |>.trueIn
            (SelfConsistentSpectralGapContext.selfConsistentSpectralGapWorldAt
              framework.superconductingMetal
              framework.selfConsistentSpectralGapModel)
            claim ()) := by
  have grounded :=
    framework.zero_temperature_solution_establishes_theory_model_grounded_gap
      represented setup calculation interpretation
  exact
    framework.toSelfConsistentSpectralGapContext
      |>.grounded_gap_transfers_every_selected_claim_to_theory_and_world
        grounded

theorem variational_state_has_finite_quasiparticle_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.nontrivialGapSolutionAt framework.pairedGroundState
        framework.zeroTemperatureGap framework.weakCouplingRegime ∧
      framework.finitePositiveGap framework.zeroTemperatureGap ∧
        framework.spectrumGappedBy framework.superconductingSpectrum
            framework.zeroTemperatureGap ∧
          framework.EquationTwoFortyGapSolutionFormulaAt ∧
            framework.quasiparticleDispersionDerived
              framework.selectedQuasiparticle framework.zeroTemperatureGap
                framework.weakCouplingRegime ∧
              framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt ∧
                framework.pairBreakingThresholdEqualsTwiceGap
                  framework.selectedPairBreakingExcitation
                    framework.zeroTemperatureGap ∧
                  framework.EquationTwoFortyNinePairBreakingThresholdFormulaAt ∧
                    0 < framework.gapMagnitude framework.zeroTemperatureGap ∧
                      framework.gapMagnitude framework.zeroTemperatureGap ≤
                          framework.quasiparticleEnergyValue
                            framework.selectedQuasiparticle ∧
                        0 < framework.pairBreakingThresholdEnergyValue
                            framework.selectedPairBreakingExcitation ∧
                          framework.PairBreakingThresholdIsAttainedMinimumAt := by
  have established :=
    framework.zero_temperature_solution_realizes_shared_spectral_gap
      setup calculation interpretation
  have localResult := calculation setup
  have sharedSpectral :=
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_exposes_spectral_content established
  have sharedSolution :=
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_exposes_nontrivial_solution established
  have minimum :=
    framework.zero_temperature_calculation_derives_attained_pair_breaking_minimum
      setup calculation
  exact
    ⟨sharedSolution, sharedSpectral.2.1, sharedSpectral.2.2,
      localResult.2.1, localResult.2.2.1, localResult.2.2.2.1,
      localResult.2.2.2.2.1, localResult.2.2.2.2.2,
      minimum.1, minimum.2.1, minimum.2.2.1, minimum.2.2.2⟩

theorem gap_solution_setup_calculation_and_bridge_establish_finite_quasiparticle_gap
    (framework : SuperconductivityFramework T)
    (solution :
      framework.nontrivialGapSolutionAt framework.pairedGroundState
        framework.zeroTemperatureGap framework.weakCouplingRegime)
    (setup : framework.ZeroTemperatureGapSetup)
    (calculation : framework.ZeroTemperatureGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.finitePositiveGap framework.zeroTemperatureGap ∧
      framework.spectrumGappedBy framework.superconductingSpectrum
          framework.zeroTemperatureGap ∧
        framework.EquationTwoFortyGapSolutionFormulaAt ∧
          framework.quasiparticleDispersionDerived
              framework.selectedQuasiparticle framework.zeroTemperatureGap
                framework.weakCouplingRegime ∧
            framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt ∧
              framework.pairBreakingThresholdEqualsTwiceGap
                framework.selectedPairBreakingExcitation
                  framework.zeroTemperatureGap ∧
                framework.EquationTwoFortyNinePairBreakingThresholdFormulaAt ∧
                  0 < framework.gapMagnitude framework.zeroTemperatureGap ∧
                    framework.gapMagnitude framework.zeroTemperatureGap ≤
                        framework.quasiparticleEnergyValue
                          framework.selectedQuasiparticle ∧
                      0 < framework.pairBreakingThresholdEnergyValue
                          framework.selectedPairBreakingExcitation ∧
                        framework.PairBreakingThresholdIsAttainedMinimumAt := by
  have localResult := calculation setup
  have spectral := interpretation solution
  have minimum :=
    framework.zero_temperature_calculation_derives_attained_pair_breaking_minimum
      setup calculation
  exact
    ⟨spectral.1, spectral.2, localResult.2.1,
      localResult.2.2.1, localResult.2.2.2.1,
      localResult.2.2.2.2.1, localResult.2.2.2.2.2,
      minimum.1, minimum.2.1, minimum.2.2.1, minimum.2.2.2⟩

/-!
## Mechanistic-explanation adapter

The selected component, activity, organization, and produced phenomenon are
kept distinct. Net attraction alone is not the gap mechanism: the adapter
also requires the organized paired state, the nontrivial gap calculation,
and the spectral interpretation.
-/

def toPairingMechanismExplanationContext
    (framework : SuperconductivityFramework T) :
    MechanisticExplanationContext
      T.PairConfiguration T.Interaction T.State T.Gap T.Regime where
  componentIn := fun pair state regime =>
    pair = framework.oppositeMomentumSpinPair ∧
      state = framework.pairedGroundState ∧
        regime = framework.weakCouplingRegime ∧
          framework.linearCombinationOfPairConfigurations state pair
  activityOf := fun interaction pair regime =>
    interaction = framework.netPairingInteraction ∧
      pair = framework.oppositeMomentumSpinPair ∧
        regime = framework.weakCouplingRegime ∧
          framework.netAttractivePairInteraction interaction
  organizedAs := fun state regime =>
    state = framework.pairedGroundState ∧
      regime = framework.weakCouplingRegime ∧
        framework.systemDescribedBy framework.superconductingMetal state ∧
          framework.descriptionValidIn state regime ∧
            framework.fixedParticleNumberState state ∧
              framework.totalSpinZeroState state ∧
                framework.pairedStateEnergyLowerThanNormal
                  state framework.normalFermiSea
  organizationProduces := fun state gap regime =>
    state = framework.pairedGroundState ∧
      gap = framework.zeroTemperatureGap ∧
        regime = framework.weakCouplingRegime ∧
          framework.nontrivialGapSolutionAt state gap regime
  predictsPhenomenon := fun gap regime =>
    gap = framework.zeroTemperatureGap ∧
      regime = framework.weakCouplingRegime ∧
        framework.finitePositiveGap gap ∧
          framework.spectrumGappedBy framework.superconductingSpectrum gap

theorem complete_pairing_route_realizes_mechanistic_gap_explanation
    (framework : SuperconductivityFramework T)
    (attractionSetup : framework.AttractivePairingSetup)
    (attractionCalculation : framework.EffectiveAttractionCalculation)
    (pairedSetup : framework.PairedGroundStateLocalSetup)
    (gapSetup : framework.ZeroTemperatureGapSetup)
    (gapCalculation : framework.ZeroTemperatureGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge) :
    framework.toPairingMechanismExplanationContext
      |>.MechanisticallyExplains
        framework.zeroTemperatureGap framework.weakCouplingRegime := by
  have attraction :=
    framework.phonon_exchange_and_screening_select_net_attractive_pair_channel
      attractionSetup attractionCalculation
  have gapResult := gapCalculation gapSetup
  have spectral := gapInterpretation gapResult.1
  have realized :
      framework.toPairingMechanismExplanationContext
        |>.MechanismRealizedFor
          framework.zeroTemperatureGap framework.weakCouplingRegime := by
    refine
      ⟨framework.oppositeMomentumSpinPair,
        framework.netPairingInteraction, framework.pairedGroundState,
        ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, pairedSetup.2.1⟩
    · exact ⟨rfl, rfl, rfl, attraction.2.1⟩
    · exact
        ⟨rfl, rfl, pairedSetup.1, gapSetup.1.1,
          pairedSetup.2.2.1, pairedSetup.2.2.2.1, gapSetup.2⟩
    · exact ⟨rfl, rfl, rfl, gapResult.1⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · exact realized
  · exact ⟨rfl, rfl, spectral.1, spectral.2⟩

def FiniteTemperatureLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.temperatureBelow framework.selectedSubcriticalTemperature
      framework.criticalTemperature ∧
    framework.temperatureRepresentsRegime
        framework.selectedSubcriticalTemperature
          framework.finiteTemperatureRegime ∧
      framework.descriptionValidIn framework.finiteTemperaturePairedState
        framework.finiteTemperatureRegime ∧
        framework.gapEquationProblemFor
          framework.finiteTemperaturePairedState
            framework.finiteTemperatureGap
              framework.finiteTemperatureRegime ∧
          framework.temperatureDependentPairedState
              framework.selectedSubcriticalTemperature =
            framework.finiteTemperaturePairedState ∧
            framework.temperatureDependentGap
                framework.selectedSubcriticalTemperature =
              framework.finiteTemperatureGap ∧
              framework.ThermalValueRepresentationAt ∧
              0 < framework.temperatureValue framework.selectedSubcriticalTemperature ∧
              framework.temperatureValue framework.selectedSubcriticalTemperature <
                framework.temperatureValue framework.criticalTemperature

def FiniteTemperatureSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.FiniteTemperatureLocalSetup ∧
    framework.finitePositiveGap framework.zeroTemperatureGap

def FiniteTemperatureCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.FiniteTemperatureSetup →
    framework.thermalData.SourceCalculationAt ∧ framework.ThermalStateFamilyReductionAt

theorem free_energy_minimization_yields_second_order_transition
    (framework : SuperconductivityFramework T)
    (setup : framework.FiniteTemperatureSetup)
    (calculation : framework.FiniteTemperatureCalculation) :
    framework.positiveGapSolutionExistsBelow
        framework.finiteTemperatureGap
          framework.selectedSubcriticalTemperature
            framework.criticalTemperature ∧
      framework.freeEnergyMinimizedBy
          framework.finiteTemperaturePairedState
            framework.selectedSubcriticalTemperature ∧
        framework.noPositiveGapSolutionAtOrAbove
            framework.criticalTemperature framework.criticalTemperature ∧
          framework.gapVanishesAt framework.zeroGap
              framework.criticalTemperature ∧
            framework.CriticalGapSquareRootAsymptotic ∧
              framework.gapFamilyClosesContinuouslyAt
                framework.temperatureDependentGap framework.zeroGap
                  framework.criticalTemperature ∧
                framework.normalStateRecoveredAt framework.normalMetal
                  framework.criticalTemperature ∧
                  framework.secondOrderTransitionAt
                    framework.superconductingMetal
                      framework.criticalTemperature := by
  rcases setup.1 with ⟨_below, _regime, _valid, _problem, selectedState, selectedGap,
    values, temperaturePositive, temperatureBelow⟩
  have representation := values
  rcases values with ⟨_boltzmann, _density, _coupling, _cutoff, criticalValue, zeroMagnitude,
    gapValues, allTemperatures⟩
  obtain ⟨source, reduction⟩ := calculation setup
  have result := framework.thermalData.the_source_calculations_derive_both_equilibrium_phases_and_the_transition source
  rcases result with ⟨domain, zeroField, window, functional, profile, coefficient, slope, slopeEstimate,
    criticalEquation, below, above, transition⟩
  have subcritical : framework.temperatureValue framework.selectedSubcriticalTemperature <
      framework.thermalData.criticalTemperature := by rw [criticalValue]; exact temperatureBelow
  have inside := subcritical.trans window
  have selected := below _ temperaturePositive subcritical
  have critical := above framework.thermalData.criticalTemperature le_rfl window
  have criticalPositive : 0 < framework.temperatureValue framework.criticalTemperature := by
    rw [← criticalValue]; exact domain.2.2.2.2
  have criticalInside : framework.temperatureValue framework.criticalTemperature <
      framework.thermalData.temperatureCeiling := by rw [← criticalValue]; exact window
  have criticalGap : framework.thermalData.gap (framework.temperatureValue framework.criticalTemperature) = 0 := by
    rw [← criticalValue]; exact critical.1
  have selectedMagnitude : framework.gapMagnitude framework.finiteTemperatureGap =
      framework.thermalData.gap (framework.temperatureValue framework.selectedSubcriticalTemperature) := by
    rw [← selectedGap]
    exact gapValues _ temperaturePositive inside
  have selectedMinimum : framework.freeEnergyMinimizedBy framework.finiteTemperaturePairedState
      framework.selectedSubcriticalTemperature := by
    have minimum := framework.thermalData.a_gap_family_minimum_bounds_every_admissible_variational_state
      (framework.temperatureValue framework.selectedSubcriticalTemperature) _
      (fun state => framework.freeEnergyValue state framework.selectedSubcriticalTemperature)
      (fun state => framework.admissibleThermalStateAt state framework.selectedSubcriticalTemperature)
      (framework.temperatureDependentPairedState framework.selectedSubcriticalTemperature)
      (reduction.2 _ temperaturePositive inside).1 (reduction.1 _ temperaturePositive inside).1
      (reduction.2 _ temperaturePositive inside).2.2 selected.2.2
    simpa only [freeEnergyMinimizedBy, selectedState] using minimum
  refine ⟨?_, selectedMinimum, ?_, ?_, ⟨representation, profile, coefficient⟩, ?_, ?_, ?_⟩
  · refine ⟨selectedGap.symm, criticalValue.symm, temperaturePositive, temperatureBelow, ?_, selectedMagnitude, ?_⟩
    · rw [selectedMagnitude]; exact selected.1
    · rw [selectedMagnitude]; exact selected.2.1
  · refine ⟨criticalValue.symm, criticalPositive, le_rfl, criticalInside, ?_⟩
    rw [← criticalValue]
    exact critical.2.2
  · exact ⟨zeroMagnitude, (gapValues _ criticalPositive criticalInside).trans criticalGap, criticalGap⟩
  · refine ⟨rfl, criticalValue.symm, zeroMagnitude, allTemperatures, gapValues, ?_⟩
    simpa only [zeroMagnitude] using transition.2.1
  · refine ⟨rfl, representation, reduction.1, domain.2.2.2.2, criticalValue.le, criticalInside, criticalGap, ?_, ?_⟩
    · intro energy
      rw [criticalGap]
      exact framework.thermalData.a_zero_gap_recovers_the_actual_normal_fermi_occupation _ energy
    · rw [(reduction.1 _ criticalPositive criticalInside).1, criticalGap,
        (reduction.1 _ criticalPositive criticalInside).2]
  · exact ⟨rfl, rfl, representation, reduction, domain, zeroField, window, functional, profile,
      coefficient, slope, slopeEstimate, criticalEquation, below, above, transition⟩

theorem finite_temperature_calculation_establishes_subcritical_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.FiniteTemperatureSetup)
    (calculation : framework.FiniteTemperatureCalculation) :
    framework.positiveGapSolutionExistsBelow
        framework.finiteTemperatureGap
          framework.selectedSubcriticalTemperature
            framework.criticalTemperature ∧
      framework.freeEnergyMinimizedBy
        framework.finiteTemperaturePairedState
          framework.selectedSubcriticalTemperature := by
  have result := framework.free_energy_minimization_yields_second_order_transition setup calculation
  exact ⟨result.1, result.2.1⟩

theorem finite_temperature_calculation_establishes_transition
    (framework : SuperconductivityFramework T)
    (setup : framework.FiniteTemperatureSetup)
    (calculation : framework.FiniteTemperatureCalculation) :
    framework.noPositiveGapSolutionAtOrAbove
        framework.criticalTemperature framework.criticalTemperature ∧
      framework.gapVanishesAt framework.zeroGap
        framework.criticalTemperature ∧
        framework.CriticalGapSquareRootAsymptotic ∧
          framework.gapFamilyClosesContinuouslyAt
            framework.temperatureDependentGap framework.zeroGap
              framework.criticalTemperature ∧
            framework.normalStateRecoveredAt framework.normalMetal
              framework.criticalTemperature ∧
              framework.secondOrderTransitionAt
                framework.superconductingMetal
                  framework.criticalTemperature := by
  exact (framework.free_energy_minimization_yields_second_order_transition setup calculation).2.2

theorem finite_temperature_transition_retains_critical_gap_closure
    (framework : SuperconductivityFramework T)
    (setup : framework.FiniteTemperatureSetup)
    (calculation : framework.FiniteTemperatureCalculation) :
    framework.CriticalGapSquareRootAsymptotic ∧
      framework.gapFamilyClosesContinuouslyAt
        framework.temperatureDependentGap framework.zeroGap
          framework.criticalTemperature := by
  have result :=
    framework.free_energy_minimization_yields_second_order_transition
      setup calculation
  exact ⟨result.2.2.2.2.1, result.2.2.2.2.2.1⟩

theorem the_thermal_calculation_minimizes_admissible_states_in_both_phases
    (framework : SuperconductivityFramework T) (setup : framework.FiniteTemperatureSetup)
    (calculation : framework.FiniteTemperatureCalculation) :
    (∀ temperature, 0 < framework.temperatureValue temperature ->
      framework.temperatureValue temperature < framework.thermalData.criticalTemperature ->
      framework.freeEnergyMinimizedBy (framework.temperatureDependentPairedState temperature) temperature) ∧
    (∀ temperature, framework.thermalData.criticalTemperature <= framework.temperatureValue temperature ->
      framework.temperatureValue temperature < framework.thermalData.temperatureCeiling ->
      framework.freeEnergyMinimizedBy (framework.temperatureDependentNormalState temperature) temperature) := by
  obtain ⟨source, reduction⟩ := calculation setup
  rcases framework.thermalData.the_source_calculations_derive_both_equilibrium_phases_and_the_transition source with
    ⟨domain, _zeroField, window, _functional, _profile, _coefficient, _slope, _slopeEstimate,
      _criticalEquation, below, above, _transition⟩
  constructor
  · intro temperature positive subcritical
    have inside := subcritical.trans window
    exact framework.thermalData.a_gap_family_minimum_bounds_every_admissible_variational_state _ _
      (fun state => framework.freeEnergyValue state temperature)
      (fun state => framework.admissibleThermalStateAt state temperature) _
      (reduction.2 temperature positive inside).1 (reduction.1 temperature positive inside).1
      (reduction.2 temperature positive inside).2.2 (below _ positive subcritical).2.2
  · intro temperature normal inside
    have positive := domain.2.2.2.2.trans_le normal
    exact framework.thermalData.a_gap_family_minimum_bounds_every_admissible_variational_state _ 0
      (fun state => framework.freeEnergyValue state temperature)
      (fun state => framework.admissibleThermalStateAt state temperature) _
      (reduction.2 temperature positive inside).2.1 (reduction.1 temperature positive inside).2
      (reduction.2 temperature positive inside).2.2 (above _ normal inside).2.1

theorem the_reported_heat_jump_controls_the_actual_one_sided_thermodynamic_jump
    (framework : SuperconductivityFramework T)
    (transition : framework.secondOrderTransitionAt framework.superconductingMetal framework.criticalTemperature)
    (reported : framework.SpecificHeatJumpRatio) :
    |framework.thermalData.criticalHeatJump /
      framework.thermalData.normalHeat framework.thermalData.criticalTemperature - (38 / 25 : Real)| <=
        framework.specificHeatJumpRatioError := by
  rcases transition with ⟨_system, _temperature, _values, _reduction, _domain, _zeroField, _window,
    _functional, _profile, _coefficient, _slope, _slopeEstimate, _criticalEquation, _below, _above, critical⟩
  rcases reported with ⟨_representation, _errorNonnegative, _normalPositive, normalValue, pairedLimit, estimate⟩
  letI := framework.thermalData.the_critical_approach_is_nontrivial
  have pairedValue := tendsto_nhds_unique pairedLimit critical.2.2.2.2.2.2
  rw [pairedValue, normalValue, add_sub_cancel_left] at estimate
  exact estimate

/-!
## Robust limiting-explanation adapter

The zero-temperature solution is the ideal member of the paper's
temperature-dependent gap family. A positive subcritical gap is not projected
from that ideal result alone: the finite-temperature calculation supplies the
robustness under de-idealization.
-/

def temperatureGapFamily
    (framework : SuperconductivityFramework T)
    (temperature : T.Temperature) :
    T.State × T.Gap × T.Temperature :=
  (framework.temperatureDependentPairedState temperature,
    framework.temperatureDependentGap temperature, temperature)

def ZeroTemperatureGapFamilyLimit
    (framework : SuperconductivityFramework T) : Prop :=
  framework.temperatureGapFamilyConvergesAt framework.temperatureGapFamily
    framework.zeroTemperature
      (framework.pairedGroundState, framework.zeroTemperatureGap)

def toGapPersistenceTranslatedDeidealizationContext
    (framework : SuperconductivityFramework T) :
    TranslatedDeidealizationContext
      (T.State × T.Gap) (T.State × T.Gap × T.Temperature)
        BCSLimitingProperty BCSLimitingProperty T.Regime where
  idealHas := fun ideal property sourceRegime =>
    sourceRegime = framework.zeroTemperatureRegime ∧
      framework.temperatureRepresentsRegime
          framework.zeroTemperature sourceRegime ∧
        ideal = (framework.pairedGroundState,
          framework.zeroTemperatureGap) ∧
          property = .nonzeroPairedGap ∧
            framework.nontrivialGapSolutionAt framework.pairedGroundState
                framework.zeroTemperatureGap framework.weakCouplingRegime ∧
              framework.finitePositiveGap framework.zeroTemperatureGap
  deidealizesTo := fun ideal concrete sourceRegime targetRegime =>
    sourceRegime = framework.zeroTemperatureRegime ∧
      targetRegime = framework.finiteTemperatureRegime ∧
        ideal = (framework.pairedGroundState,
          framework.zeroTemperatureGap) ∧
          concrete = framework.temperatureGapFamily
            framework.selectedSubcriticalTemperature ∧
            framework.ZeroTemperatureGapFamilyLimit ∧
              framework.temperatureBelow
                  concrete.2.2 framework.criticalTemperature ∧
                framework.temperatureRepresentsRegime
                    concrete.2.2 targetRegime ∧
                  framework.descriptionValidIn concrete.1 targetRegime
  propertyTranslation :=
    fun idealProperty concreteProperty sourceRegime targetRegime =>
      sourceRegime = framework.zeroTemperatureRegime ∧
        targetRegime = framework.finiteTemperatureRegime ∧
          idealProperty = .nonzeroPairedGap ∧
            concreteProperty = .nonzeroPairedGap
  concreteHas := fun concrete property targetRegime =>
    property = .nonzeroPairedGap ∧
      targetRegime = framework.finiteTemperatureRegime ∧
        framework.positiveGapSolutionExistsBelow
              concrete.2.1 concrete.2.2 framework.criticalTemperature ∧
            framework.freeEnergyMinimizedBy concrete.1 concrete.2.2

def GapLimitingExplanation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ZeroTemperatureGapFamilyLimit ∧
    (framework.toGapPersistenceTranslatedDeidealizationContext
      |>.PropertyRobustUnderDeidealizationAt
        (framework.pairedGroundState, framework.zeroTemperatureGap)
        .nonzeroPairedGap .nonzeroPairedGap
          framework.zeroTemperatureRegime framework.finiteTemperatureRegime) ∧
      (framework.toGapPersistenceTranslatedDeidealizationContext
        |>.deidealizesTo
          (framework.pairedGroundState, framework.zeroTemperatureGap)
          (framework.temperatureGapFamily
            framework.selectedSubcriticalTemperature)
          framework.zeroTemperatureRegime framework.finiteTemperatureRegime)

theorem zero_temperature_limit_and_subcritical_calculation_realize_limiting_gap_explanation
    (framework : SuperconductivityFramework T)
    (zeroSetup : framework.ZeroTemperatureGapSetup)
    (zeroCalculation : framework.ZeroTemperatureGapCalculation)
    (zeroInterpretation : framework.GapInterpretationBridge)
    (finiteSetup : framework.FiniteTemperatureSetup)
    (finiteCalculation : framework.FiniteTemperatureCalculation)
    (limit : framework.ZeroTemperatureGapFamilyLimit) :
    framework.GapLimitingExplanation := by
  have zeroResult := zeroCalculation zeroSetup
  have zeroSpectral := zeroInterpretation zeroResult.1
  have finiteResult := framework.finite_temperature_calculation_establishes_subcritical_gap finiteSetup finiteCalculation
  have selectedState := finiteSetup.1.2.2.2.2.1
  have selectedGap := finiteSetup.1.2.2.2.2.2.1
  let context := framework.toGapPersistenceTranslatedDeidealizationContext
  have idealProperty :
      context.idealHas
        (framework.pairedGroundState, framework.zeroTemperatureGap)
          .nonzeroPairedGap framework.zeroTemperatureRegime :=
    ⟨rfl, zeroSetup.1.2.1, rfl, rfl, zeroResult.1, zeroSpectral.1⟩
  have translation :
      context.propertyTranslation
        .nonzeroPairedGap .nonzeroPairedGap
          framework.zeroTemperatureRegime
            framework.finiteTemperatureRegime :=
    ⟨rfl, rfl, rfl, rfl⟩
  have deidealizes :
      context.deidealizesTo
        (framework.pairedGroundState, framework.zeroTemperatureGap)
        (framework.temperatureGapFamily
          framework.selectedSubcriticalTemperature)
        framework.zeroTemperatureRegime
          framework.finiteTemperatureRegime :=
    ⟨rfl, rfl, rfl, rfl, limit,
        by simpa [temperatureGapFamily] using finiteSetup.1.1,
        by simpa [temperatureGapFamily] using finiteSetup.1.2.1,
        by simpa [temperatureGapFamily, selectedState] using
          finiteSetup.1.2.2.1⟩
  refine ⟨limit, ⟨idealProperty, translation, ?_⟩, deidealizes⟩
  intro concrete concreteDeidealizes
  rcases concreteDeidealizes with
    ⟨_sourceRegime, _targetRegime, _ideal, concreteEquality,
      _limit, _below, _temperatureRegime, _valid⟩
  subst concrete
  exact ⟨rfl, rfl,
    by simpa [temperatureGapFamily, selectedGap] using finiteResult.1,
    by simpa [temperatureGapFamily, selectedState] using
      finiteResult.2⟩

theorem limiting_gap_explanation_realizes_translated_property_robustness
    (framework : SuperconductivityFramework T)
    (explanation : framework.GapLimitingExplanation) :
    framework.toGapPersistenceTranslatedDeidealizationContext
      |>.PropertyRobustUnderDeidealizationAt
        (framework.pairedGroundState, framework.zeroTemperatureGap)
        .nonzeroPairedGap .nonzeroPairedGap
          framework.zeroTemperatureRegime
            framework.finiteTemperatureRegime :=
  explanation.2.1

theorem limiting_gap_explanation_reaches_selected_subcritical_state
    (framework : SuperconductivityFramework T)
    (explanation : framework.GapLimitingExplanation) :
    framework.toGapPersistenceTranslatedDeidealizationContext.concreteHas
      (framework.temperatureGapFamily
        framework.selectedSubcriticalTemperature)
      .nonzeroPairedGap framework.finiteTemperatureRegime :=
  selected_deidealization_transfer_exposes_concrete_property
    framework.toGapPersistenceTranslatedDeidealizationContext
      (framework.pairedGroundState, framework.zeroTemperatureGap)
      (framework.temperatureGapFamily
        framework.selectedSubcriticalTemperature)
      .nonzeroPairedGap .nonzeroPairedGap
      framework.zeroTemperatureRegime framework.finiteTemperatureRegime
      (robust_translated_deidealization_reaches_selected_transfer
        framework.toGapPersistenceTranslatedDeidealizationContext
        (framework.pairedGroundState, framework.zeroTemperatureGap)
        (framework.temperatureGapFamily
          framework.selectedSubcriticalTemperature)
        .nonzeroPairedGap .nonzeroPairedGap
        framework.zeroTemperatureRegime framework.finiteTemperatureRegime
        (framework
          |>.limiting_gap_explanation_realizes_translated_property_robustness
            explanation)
        explanation.2.2)

def ThermodynamicSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.nontrivialGapSolutionAt framework.pairedGroundState
      framework.zeroTemperatureGap framework.weakCouplingRegime ∧
    framework.secondOrderTransitionAt framework.superconductingMetal
        framework.criticalTemperature

def ThermodynamicCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ThermodynamicSetup →
    framework.WeakCouplingGapRatio ∧
      framework.ConditionalTransitionTemperatureHasIsotopeScaling ∧
        framework.CriticalFieldFromFreeEnergyDifference ∧
          framework.SpecificHeatJumpRatio ∧
            framework.ActivatedLowTemperatureSpecificHeat

def EquilibriumEvidenceBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.WeakCouplingGapRatio →
    framework.SpecificHeatJumpRatio →
      framework.ActivatedLowTemperatureSpecificHeat →
        framework.thermodynamicPredictionsAgreeWith
          framework.superconductingMetal framework.equilibriumDataset

theorem gap_and_free_energy_calculations_yield_thermodynamic_predictions
    (framework : SuperconductivityFramework T)
    (setup : framework.ThermodynamicSetup)
    (calculation : framework.ThermodynamicCalculation)
    (evidence : framework.EquilibriumEvidenceBridge) :
    framework.WeakCouplingGapRatio ∧
      framework.ConditionalTransitionTemperatureHasIsotopeScaling ∧
        framework.CriticalFieldFromFreeEnergyDifference ∧
          framework.SpecificHeatJumpRatio ∧
            framework.ActivatedLowTemperatureSpecificHeat ∧
              framework.thermodynamicPredictionsAgreeWith
                framework.superconductingMetal
                  framework.equilibriumDataset := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2,
      evidence result.1 result.2.2.2.1 result.2.2.2.2⟩

theorem thermodynamic_calculation_establishes_relations
    (framework : SuperconductivityFramework T)
    (setup : framework.ThermodynamicSetup)
    (calculation : framework.ThermodynamicCalculation) :
    framework.WeakCouplingGapRatio ∧
      framework.ConditionalTransitionTemperatureHasIsotopeScaling ∧
        framework.CriticalFieldFromFreeEnergyDifference ∧
          framework.SpecificHeatJumpRatio ∧
            framework.ActivatedLowTemperatureSpecificHeat :=
  calculation setup

theorem thermodynamic_relations_and_evidence_establish_agreement
    (framework : SuperconductivityFramework T)
    (relations :
      framework.WeakCouplingGapRatio ∧
        framework.ConditionalTransitionTemperatureHasIsotopeScaling ∧
          framework.CriticalFieldFromFreeEnergyDifference ∧
            framework.SpecificHeatJumpRatio ∧
              framework.ActivatedLowTemperatureSpecificHeat)
    (evidence : framework.EquilibriumEvidenceBridge) :
    framework.thermodynamicPredictionsAgreeWith
      framework.superconductingMetal framework.equilibriumDataset :=
  evidence relations.1 relations.2.2.2.1 relations.2.2.2.2

def CoherenceFactorLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.excitedStatesCorrespondToNormalBlochExcitations
      framework.superconductingSpectrum framework.normalSpectrum ∧
    framework.excitationInSpectrum framework.selectedQuasiparticle
        framework.superconductingSpectrum ∧
      framework.processHasCoherenceCase framework.ultrasonicAbsorption
          .caseI ∧
        framework.processHasCoherenceCase framework.nuclearSpinRelaxation
            .caseII ∧
          framework.processHasCoherenceCase framework.electromagneticAbsorption
              .caseII ∧
            framework.processHasCoherenceCase
              framework.transverseCurrentMatrixElement .caseII

def CoherenceFactorSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.CoherenceFactorLocalSetup ∧
    framework.spectrumGappedBy framework.superconductingSpectrum
      framework.zeroTemperatureGap

def CoherenceFactorCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.CoherenceFactorSetup →
    framework.coherenceFactorDerivedFor .caseI ∧
      framework.coherenceFactorDerivedFor .caseII ∧
        framework.coherenceChangesTransitionProbability
          framework.ultrasonicAbsorption
            framework.superconductingSpectrum ∧
          framework.coherenceChangesTransitionProbability
            framework.nuclearSpinRelaxation
              framework.superconductingSpectrum ∧
            framework.coherenceChangesTransitionProbability
              framework.electromagneticAbsorption
                framework.superconductingSpectrum ∧
              framework.coherenceCasesYieldDifferentTransitionProbabilities
                  .caseI .caseII ∧
              framework.zeroTemperatureAbsorptionRequiresPairBreakingThreshold
                framework.electromagneticAbsorption
                  framework.selectedPairBreakingExcitation

def CoherenceFactorResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.processHasCoherenceCase framework.ultrasonicAbsorption .caseI ∧
    framework.processHasCoherenceCase framework.nuclearSpinRelaxation .caseII ∧
      framework.processHasCoherenceCase framework.electromagneticAbsorption
          .caseII ∧
        framework.processHasCoherenceCase
            framework.transverseCurrentMatrixElement .caseII ∧
          framework.coherenceFactorDerivedFor .caseI ∧
            framework.coherenceFactorDerivedFor .caseII ∧
              framework.coherenceChangesTransitionProbability
                  framework.ultrasonicAbsorption
                    framework.superconductingSpectrum ∧
                framework.coherenceChangesTransitionProbability
                    framework.nuclearSpinRelaxation
                      framework.superconductingSpectrum ∧
                  framework.coherenceChangesTransitionProbability
                      framework.electromagneticAbsorption
                        framework.superconductingSpectrum ∧
                    framework.coherenceCasesYieldDifferentTransitionProbabilities
                        .caseI .caseII ∧
                      framework.zeroTemperatureAbsorptionRequiresPairBreakingThreshold
                        framework.electromagneticAbsorption
                          framework.selectedPairBreakingExcitation

def CoherenceEvidenceBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.coherenceChangesTransitionProbability
      framework.nuclearSpinRelaxation framework.superconductingSpectrum →
    framework.coherenceChangesTransitionProbability
        framework.ultrasonicAbsorption framework.superconductingSpectrum →
      framework.coherenceCasesYieldDifferentTransitionProbabilities
          .caseI .caseII →
        framework.coherencePredictionsSupportedBy framework.equilibriumDataset

theorem matrix_elements_distinguish_coherence_sensitive_processes
    (framework : SuperconductivityFramework T)
    (setup : framework.CoherenceFactorSetup)
    (calculation : framework.CoherenceFactorCalculation)
    (evidence : framework.CoherenceEvidenceBridge) :
    framework.CoherenceFactorResult ∧
      framework.coherencePredictionsSupportedBy
        framework.equilibriumDataset := by
  have result := calculation setup
  exact
    ⟨⟨setup.1.2.2.1, setup.1.2.2.2.1, setup.1.2.2.2.2.1,
        setup.1.2.2.2.2.2, result.1, result.2.1, result.2.2.1,
        result.2.2.2.1, result.2.2.2.2.1,
        result.2.2.2.2.2.1, result.2.2.2.2.2.2⟩,
      evidence result.2.2.2.1 result.2.2.1
        result.2.2.2.2.2.1⟩

theorem coherence_calculation_establishes_results
    (framework : SuperconductivityFramework T)
    (setup : framework.CoherenceFactorSetup)
    (calculation : framework.CoherenceFactorCalculation) :
    framework.CoherenceFactorResult := by
  have result := calculation setup
  exact
    ⟨setup.1.2.2.1, setup.1.2.2.2.1, setup.1.2.2.2.2.1,
      setup.1.2.2.2.2.2, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.1, result.2.2.2.2.2.2⟩

theorem coherence_results_and_evidence_establish_agreement
    (framework : SuperconductivityFramework T)
    (results : framework.CoherenceFactorResult)
    (evidence : framework.CoherenceEvidenceBridge) :
    framework.coherencePredictionsSupportedBy framework.equilibriumDataset := by
  rcases results with
    ⟨_ultrasonicCase, _nuclearCase, _electromagneticCase,
      _transverseCase, _factorI, _factorII, ultrasonicChange,
      nuclearChange, _electromagneticChange, differentCases,
      _threshold⟩
  exact evidence nuclearChange ultrasonicChange differentCases

theorem coherence_result_retains_transverse_case_II
    (framework : SuperconductivityFramework T)
    (result : framework.CoherenceFactorResult) :
    framework.processHasCoherenceCase
      framework.transverseCurrentMatrixElement .caseII :=
  result.2.2.2.1

theorem coherence_result_supplies_case_II_factor
    (framework : SuperconductivityFramework T)
    (result : framework.CoherenceFactorResult) :
    framework.coherenceFactorDerivedFor .caseII :=
  result.2.2.2.2.2.1

/--
The section-V scalar readout is attached to the exact selected response,
currents, transverse vector potential, metal, superconducting gap, and
gapless comparison used by this paper-local framework.
-/
def LongWavelengthMeissnerFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : SuperconductivityFramework T) : Prop :=
  let readout := framework.longWavelengthMeissnerFormulaReadout
  readout.response = framework.electromagneticResponse /\
    readout.inducedCurrent = framework.inducedCurrent /\
      readout.paramagneticCurrent = framework.paramagneticCurrent /\
        readout.diamagneticCurrent = framework.diamagneticCurrent /\
          readout.vectorPotential = framework.transverseVectorPotential /\
            readout.system = framework.superconductingMetal /\
              readout.selectedTemperature =
                framework.selectedResponseTemperature /\
                readout.zeroTemperature = framework.zeroTemperature /\
                  readout.criticalTemperature =
                    framework.criticalTemperature /\
                    readout.gapMagnitudeValue =
                      framework.gapMagnitude
                        (framework.temperatureDependentGap
                          framework.selectedResponseTemperature) /\
                      readout.gaplessLimitGapMagnitudeValue =
                        framework.gapMagnitude framework.zeroGap /\
                        readout.zeroTemperatureLondonConstantValue =
                          framework.londonConstantValueAt
                            framework.zeroTemperature /\
                          readout.temperatureDependentLondonConstantValue =
                            framework.londonConstantValueAt
                              framework.selectedResponseTemperature /\
                            readout.zeroTemperatureLondonRatioValue =
                              framework.londonRatioValueAt
                                framework.zeroTemperature /\
                              readout.criticalTemperatureLondonRatioValue =
                                framework.londonRatioValueAt
                                  framework.criticalTemperature /\
                                0 < framework.boltzmannConstant /\
                                0 < framework.temperatureValue framework.selectedResponseTemperature /\
                                readout.inverseTemperatureValue =
                                  1 / (framework.boltzmannConstant *
                                    framework.temperatureValue framework.selectedResponseTemperature) /\
                                forall temperature : T.Temperature,
                                  0 < framework.temperatureValue temperature ->
                                  readout.gapAtInverseTemperature
                                    (1 / (framework.boltzmannConstant *
                                      framework.temperatureValue temperature)) =
                                    framework.gapMagnitude (framework.temperatureDependentGap temperature)

def SelectedLongWavelengthMeissnerFormulaPackageAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.LongWavelengthMeissnerFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.longWavelengthMeissnerFormulaReadout.SourceFormulaAt

def MeissnerLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.descriptionValidIn framework.pairedGroundState
      framework.linearResponseRegime ∧
    framework.fieldStaticIn framework.transverseVectorPotential
        framework.linearResponseRegime ∧
      framework.fieldTransverseIn framework.transverseVectorPotential
          framework.linearResponseRegime ∧
        framework.linearResponseCalculationAt framework.electromagneticResponse
            framework.linearResponseRegime ∧
          framework.currentDecomposesInto framework.inducedCurrent
            framework.paramagneticCurrent framework.diamagneticCurrent

def MeissnerSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.MeissnerLocalSetup ∧
    framework.processHasCoherenceCase
        framework.transverseCurrentMatrixElement .caseII ∧
      framework.coherenceFactorDerivedFor .caseII

def ElectromagneticResponseCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.MeissnerSetup →
    framework.inducedCurrentFunctionalOf framework.inducedCurrent
        framework.transverseVectorPotential framework.pippardKernel ∧
        framework.longWavelengthCurrentOpposesField framework.inducedCurrent
          framework.transverseVectorPotential ∧
        framework.nonlocalKernelHasPippardForm framework.pippardKernel ∧
          framework.penetrationDepthCalculatedFor
            framework.superconductingMetal ∧
            framework.SelectedLongWavelengthMeissnerFormulaPackageAt

theorem electromagnetic_response_calculation_retains_printed_long_wavelength_formula_package
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation) :
    framework.SelectedLongWavelengthMeissnerFormulaPackageAt :=
  (calculation setup).2.2.2.2

def MeissnerAndNonlocalResponseResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.inducedCurrentFunctionalOf framework.inducedCurrent
      framework.transverseVectorPotential framework.pippardKernel ∧
    framework.longWavelengthCurrentOpposesField framework.inducedCurrent
        framework.transverseVectorPotential ∧
      framework.fieldExpelledFromBulk framework.superconductingMetal
        framework.transverseVectorPotential ∧
        framework.nonlocalKernelHasPippardForm framework.pippardKernel ∧
          framework.penetrationDepthCalculatedFor
              framework.superconductingMetal ∧
            framework.SelectedLongWavelengthMeissnerFormulaPackageAt

/-- The main electromagnetic result contains a current family with a
nonzero transverse London limit, not merely a named screening flag. -/
theorem meissner_result_exhibits_actual_transverse_london_limit
    (framework : SuperconductivityFramework T)
    (result : framework.MeissnerAndNonlocalResponseResult) :
    framework.longWavelengthMeissnerFormulaReadout.toSpatialResponseFamily
      |>.NonvacuousTransverseLondonLimitAt
        framework.longWavelengthMeissnerFormulaReadout.londonStiffness :=
  framework.longWavelengthMeissnerFormulaReadout
    |>.source_formula_exhibits_actual_transverse_london_limit result.2.2.2.2.2.2

def MeissnerInterpretationBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.longWavelengthCurrentOpposesField framework.inducedCurrent
      framework.transverseVectorPotential →
    framework.fieldExpelledFromBulk framework.superconductingMetal
      framework.transverseVectorPotential

def PenetrationEvidenceBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.penetrationDepthCalculatedFor framework.superconductingMetal →
    framework.penetrationDepthAgreesWith framework.superconductingMetal
      framework.equilibriumDataset

theorem linear_response_establishes_meissner_effect_and_nonlocal_kernel
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge)
    (evidence : framework.PenetrationEvidenceBridge) :
    framework.inducedCurrentFunctionalOf framework.inducedCurrent
        framework.transverseVectorPotential framework.pippardKernel ∧
      framework.longWavelengthCurrentOpposesField framework.inducedCurrent
          framework.transverseVectorPotential ∧
        framework.fieldExpelledFromBulk framework.superconductingMetal
            framework.transverseVectorPotential ∧
          framework.nonlocalKernelHasPippardForm framework.pippardKernel ∧
            framework.penetrationDepthCalculatedFor
                framework.superconductingMetal ∧
              framework.SelectedLongWavelengthMeissnerFormulaPackageAt ∧
                framework.penetrationDepthAgreesWith
                  framework.superconductingMetal
                    framework.equilibriumDataset := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, interpretation result.2.1,
      result.2.2.1, result.2.2.2.1, result.2.2.2.2,
      evidence result.2.2.2.1⟩

theorem response_calculation_and_bridge_establish_meissner_and_nonlocal_response
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.MeissnerAndNonlocalResponseResult := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, interpretation result.2.1,
      result.2.2.1, result.2.2.2.1, result.2.2.2.2⟩

theorem response_results_and_penetration_evidence_establish_agreement
    (framework : SuperconductivityFramework T)
    (results : framework.MeissnerAndNonlocalResponseResult)
    (evidence : framework.PenetrationEvidenceBridge) :
    framework.penetrationDepthAgreesWith framework.superconductingMetal
      framework.equilibriumDataset :=
  evidence results.2.2.2.2.1

theorem bcs_meissner_setup_realizes_shared_transverse_response_setup
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseResponseSetupAt
        framework.meissnerScreeningModel := by
  exact
    ⟨framework.meissner_screening_model_retains_paper_semantics,
      setup.1.1, ⟨setup.1.2.1, setup.1.2.2.1⟩,
      rfl, rfl, rfl, rfl, rfl, rfl,
      setup.1.2.2.2.1, setup.1.2.2.2.2⟩

theorem bcs_response_calculation_realizes_shared_induced_current
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation) :
    framework.toTransverseMeissnerScreeningContext
      |>.InducedCurrentCalculationAt
        framework.meissnerScreeningModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨valid, ⟨staticTransverse, responseSetup⟩⟩
  rcases staticTransverse with ⟨static, transverse⟩
  rcases responseSetup with
    ⟨_description, _system, _response, _current, _field, _regime,
      linear, decomposes⟩
  rcases setup with ⟨_cachedLocalSetup, coherenceCase, coherenceFactor⟩
  have localSetup : framework.MeissnerSetup :=
    ⟨⟨valid, static, transverse, linear, decomposes⟩,
      coherenceCase, coherenceFactor⟩
  have result := calculation localSetup
  exact
    ⟨⟨rfl, rfl, rfl, rfl, result.1⟩,
      ⟨rfl, rfl, rfl, result.2.1⟩⟩

theorem bcs_field_expulsion_realizes_shared_interpretation_bridge
    (framework : SuperconductivityFramework T)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.FieldExclusionBridgeAt
        framework.meissnerScreeningModel := by
  intro opposing
  exact
    ⟨rfl, rfl, rfl,
      interpretation opposing.2.2.2⟩

/--
The established zero-temperature gap supplies the excitation membership and
gapped spectrum used to calculate the BCS coherence factors. The remaining
normal-state comparison and linear-response conditions are independent
paper-local inputs.

Primary-source anchors: Physical Review pp. 1183, 1190-1192. The gap and
quasiparticle spectrum are established before the coherence-factor
calculation. Section V explicitly uses the lower-sign case-II factor for the
transverse electromagnetic current matrix element.
-/
theorem established_gap_and_coherence_inputs_make_meissner_setup
    (framework : SuperconductivityFramework T)
    (establishedGap :
      framework.toSelfConsistentSpectralGapContext
        |>.EstablishedSelfConsistentSpectralGapAt
          framework.selfConsistentSpectralGapModel)
    (coherenceLocalSetup : framework.CoherenceFactorLocalSetup)
    (coherenceCalculation : framework.CoherenceFactorCalculation)
    (localSetup : framework.MeissnerLocalSetup) :
    framework.MeissnerSetup := by
  have spectral :=
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_exposes_spectral_content establishedGap
  have coherenceSetup : framework.CoherenceFactorSetup :=
    ⟨coherenceLocalSetup, spectral.2.2⟩
  have coherenceResult := coherenceCalculation coherenceSetup
  exact
    ⟨localSetup, coherenceLocalSetup.2.2.2.2.2,
      coherenceResult.2.1⟩

/--
BCS realizes the paper-local admissibility bridge from its established gap
route to the shared transverse-response setup through the coherence-factor
calculation. The bridge does not identify a finite gap with screening.
-/
theorem established_gap_is_admissible_for_bcs_transverse_response_setup
    (framework : SuperconductivityFramework T)
    (coherenceLocalSetup : framework.CoherenceFactorLocalSetup)
    (coherenceCalculation : framework.CoherenceFactorCalculation)
    (localSetup : framework.MeissnerLocalSetup) :
    framework.toTransverseMeissnerScreeningContext
      |>.EstablishedGapAdmissibleForTransverseResponseSetupAt
        framework.toSelfConsistentSpectralGapContext
        framework.selfConsistentSpectralGapModel
        framework.meissnerScreeningModel := by
  intro _gapRoute _nontrivial excitationInSpectrum _finiteGap gappedSpectrum
  have coherenceSetup : framework.CoherenceFactorSetup :=
    ⟨⟨coherenceLocalSetup.1, excitationInSpectrum,
        coherenceLocalSetup.2.2.1, coherenceLocalSetup.2.2.2.1,
        coherenceLocalSetup.2.2.2.2.1,
        coherenceLocalSetup.2.2.2.2.2⟩,
      gappedSpectrum⟩
  have coherenceResult := coherenceCalculation coherenceSetup
  exact
    framework.bcs_meissner_setup_realizes_shared_transverse_response_setup
      ⟨localSetup, coherenceSetup.1.2.2.2.2.2,
        coherenceResult.2.1⟩

/--
BCS's direct shared route retains the selected transverse response rather
than identifying superconductivity with field exclusion by definition.

Primary-source anchor: BCS 1957, section V, pp. 1193-1197, especially
equation (5.26) and the surrounding long-wavelength argument that a nonzero
current opposite the vector potential expels the magnetic field from the
interior.
-/
theorem bcs_inputs_make_shared_meissner_screening_route_applicable
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningRouteApplicableAt
        framework.meissnerScreeningModel :=
  framework.toTransverseMeissnerScreeningContext
    |>.setup_calculation_and_bridge_make_screening_route_applicable
      (framework
        |>.bcs_meissner_setup_realizes_shared_transverse_response_setup setup)
      (framework
        |>.bcs_response_calculation_realizes_shared_induced_current
          setup calculation)
      (framework
        |>.bcs_field_expulsion_realizes_shared_interpretation_bridge
          interpretation)

/--
The source-order BCS route composes the established self-consistent gap,
coherence-factor calculation, transverse-current calculation, and field
expulsion interpretation.
-/
theorem gap_supported_bcs_inputs_make_shared_meissner_screening_route_applicable
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.ZeroTemperatureGapSetup)
    (gapCalculation : framework.ZeroTemperatureGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (coherenceLocalSetup : framework.CoherenceFactorLocalSetup)
    (coherenceCalculation : framework.CoherenceFactorCalculation)
    (localSetup : framework.MeissnerLocalSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningRouteApplicableAt
        framework.meissnerScreeningModel := by
  have establishedGap :=
    framework.zero_temperature_solution_realizes_shared_spectral_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework.established_gap_and_coherence_inputs_make_meissner_setup
      establishedGap coherenceLocalSetup coherenceCalculation localSetup
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.compatible_gap_and_screening_calculations_make_route_applicable
        framework.toSelfConsistentSpectralGapContext establishedGap
        (framework
          |>.established_gap_is_admissible_for_bcs_transverse_response_setup
            coherenceLocalSetup coherenceCalculation localSetup)
        (framework
          |>.bcs_response_calculation_realizes_shared_induced_current
            meissnerSetup calculation)
        (framework
          |>.bcs_field_expulsion_realizes_shared_interpretation_bridge
            interpretation)

/-!
Raw section-V source chain. Physical Review p. 1194 first states the
long-wavelength criterion: a nonzero induced current opposite to the vector
potential implies field expulsion and perfect diamagnetism. Equations
(5.18)-(5.24) calculate the paramagnetic current and equations (5.25)-(5.29)
combine it with the diamagnetic current. The relation retains the upstream
zero-temperature gap and coherence-factor preparation, that response
calculation, and the separate field-expulsion bridge, but no shared screening
endpoint or mechanistic explanation.
-/
def bcsTransverseMeissnerScreeningDerivationObtains
    (framework : SuperconductivityFramework T) :
    BCSTransverseMeissnerScreeningDerivation → Prop
  | .coherenceFactorParamagneticDiamagneticLongWavelengthResponse =>
      framework.ZeroTemperatureGapSetup ∧
        framework.ZeroTemperatureGapCalculation ∧
          framework.GapInterpretationBridge ∧
            framework.CoherenceFactorLocalSetup ∧
              framework.CoherenceFactorCalculation ∧
                framework.MeissnerLocalSetup ∧
                  framework.ElectromagneticResponseCalculation ∧
                    framework.MeissnerInterpretationBridge

theorem bcs_source_derivation_makes_shared_screening_route_applicable
    (framework : SuperconductivityFramework T)
    (source : framework.bcsTransverseMeissnerScreeningDerivationObtains
      .coherenceFactorParamagneticDiamagneticLongWavelengthResponse) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningRouteApplicableAt
        framework.meissnerScreeningModel := by
  rcases source with
    ⟨gapSetup, gapCalculation, gapInterpretation, coherenceLocalSetup,
      coherenceCalculation, localSetup, calculation, interpretation⟩
  exact
    framework
      |>.gap_supported_bcs_inputs_make_shared_meissner_screening_route_applicable
        gapSetup gapCalculation gapInterpretation coherenceLocalSetup
          coherenceCalculation localSetup calculation interpretation

/--
BCS, Physical Review pp. 1183 and 1190-1197: the zero-temperature gap and
coherence-factor calculations prepare the electromagnetic response, but do not
themselves constitute screening. Section V then evaluates the paramagnetic and
diamagnetic current, obtains the opposing long-wavelength current in equations
(5.18)-(5.29), and interprets the response as bulk magnetic-field exclusion.
These source stages directly realize the shared mechanism before any terminal
paper-local or shared screening endpoint is available.
-/
theorem bcs_source_inputs_realize_mechanistic_transverse_meissner_screening_explanation
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.ZeroTemperatureGapSetup)
    (gapCalculation : framework.ZeroTemperatureGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (coherenceLocalSetup : framework.CoherenceFactorLocalSetup)
    (coherenceCalculation : framework.CoherenceFactorCalculation)
    (localSetup : framework.MeissnerLocalSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.meissnerScreeningModel
      |>.DirectMechanisticTransverseMeissnerScreeningExplanationAt :=
  framework.toTransverseMeissnerScreeningContext
    |>.applicable_route_realizes_mechanistic_transverse_meissner_screening_explanation
      (framework
        |>.gap_supported_bcs_inputs_make_shared_meissner_screening_route_applicable
          gapSetup gapCalculation gapInterpretation coherenceLocalSetup
            coherenceCalculation localSetup calculation interpretation)

theorem
    bcs_source_derivation_realizes_source_mechanistic_transverse_meissner_screening_explanation
    (framework : SuperconductivityFramework T)
    (source : framework.bcsTransverseMeissnerScreeningDerivationObtains
      .coherenceFactorParamagneticDiamagneticLongWavelengthResponse) :
    framework.meissnerScreeningModel
      |>.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
        .coherenceFactorParamagneticDiamagneticLongWavelengthResponse
          framework.bcsTransverseMeissnerScreeningDerivationObtains :=
  framework.toTransverseMeissnerScreeningContext
    |>.source_derivation_and_applicable_route_realize_source_mechanistic_transverse_screening_explanation
      .coherenceFactorParamagneticDiamagneticLongWavelengthResponse
      framework.bcsTransverseMeissnerScreeningDerivationObtains
      source
      (framework
        |>.bcs_source_derivation_makes_shared_screening_route_applicable
          source)

/--
BCS's complete source route retains both source-sensitive stages: the
variational pairing calculation explains the selected quasiparticle gap, and
the later coherence-factor electromagnetic calculation explains transverse
screening. The conjunction prevents the screening endpoint from erasing its
upstream gap provenance.
-/
theorem bcs_source_derivation_realizes_source_gap_and_screening_explanations
    (framework : SuperconductivityFramework T)
    (source : framework.bcsTransverseMeissnerScreeningDerivationObtains
      .coherenceFactorParamagneticDiamagneticLongWavelengthResponse) :
    (framework.toSelfConsistentSpectralGapContext
      |>.SourceStructuralSelfConsistentSpectralGapExplanationAt
        framework.selfConsistentSpectralGapModel
          .coherentVariationalPairingGapAndPairBreakingSpectrum
            framework.BCSSelfConsistentSpectralGapDerivationObtains) ∧
      (framework.meissnerScreeningModel
        |>.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
          .coherenceFactorParamagneticDiamagneticLongWavelengthResponse
            framework.bcsTransverseMeissnerScreeningDerivationObtains) :=
  ⟨framework
      |>.zero_temperature_gap_route_realizes_source_structural_self_consistent_spectral_gap_explanation
        source.1 source.2.1 source.2.2.1,
    framework
      |>.bcs_source_derivation_realizes_source_mechanistic_transverse_meissner_screening_explanation
        source⟩

/--
BCS's source-specific join preserves the variational gap, selected
quasiparticle and pair-breaking formulas, electromagnetic coherence case II,
the original paramagnetic/diamagnetic/London-current package, nonlocal
Pippard response, penetration depth, and the separate field-expulsion step.
-/
def bcsGapMeissnerHandoffDerivationObtains
    (framework : SuperconductivityFramework T) :
    BCSGapMeissnerHandoffDerivation -> Prop
  | .variationalGapCaseIICoherenceLondonCurrentsAndFieldExpulsion =>
      framework.BCSSelfConsistentSpectralGapDerivationObtains
          .coherentVariationalPairingGapAndPairBreakingSpectrum ∧
        framework.bcsTransverseMeissnerScreeningDerivationObtains
            .coherenceFactorParamagneticDiamagneticLongWavelengthResponse ∧
          framework.EquationTwoFortyGapSolutionFormulaAt ∧
            framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt ∧
              framework.EquationTwoFortyNinePairBreakingThresholdFormulaAt ∧
                framework.processHasCoherenceCase
                    framework.transverseCurrentMatrixElement .caseII ∧
                  framework.coherenceFactorDerivedFor .caseII ∧
                    framework.SelectedLongWavelengthMeissnerFormulaPackageAt ∧
                      framework.nonlocalKernelHasPippardForm
                          framework.pippardKernel ∧
                        framework.penetrationDepthCalculatedFor
                            framework.superconductingMetal ∧
                          framework.fieldExpelledFromBulk
                            framework.superconductingMetal
                              framework.transverseVectorPotential

theorem bcs_response_realizes_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.EstablishedTransverseMeissnerScreeningAt
        framework.meissnerScreeningModel :=
  framework.toTransverseMeissnerScreeningContext
    |>.applicable_route_establishes_transverse_meissner_screening
      (framework
        |>.bcs_inputs_make_shared_meissner_screening_route_applicable
          setup calculation interpretation)

theorem
    bcs_response_exhibits_nonvacuous_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.meissnerScreeningModel
      |>.NonvacuousTransverseMeissnerScreeningAt :=
  framework.toTransverseMeissnerScreeningContext
    |>.established_screening_exhibits_nonvacuous_transverse_meissner_screening
      (framework
        |>.bcs_response_realizes_shared_transverse_meissner_screening
          setup calculation interpretation)

/--
The composed source-order route establishes the shared finite-regime
screening result while retaining the zero-temperature gap calculation as an
explicit upstream dependency.
-/
theorem gap_supported_bcs_response_realizes_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.ZeroTemperatureGapSetup)
    (gapCalculation : framework.ZeroTemperatureGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (coherenceLocalSetup : framework.CoherenceFactorLocalSetup)
    (coherenceCalculation : framework.CoherenceFactorCalculation)
    (localSetup : framework.MeissnerLocalSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.EstablishedTransverseMeissnerScreeningAt
        framework.meissnerScreeningModel := by
  have establishedGap :=
    framework.zero_temperature_solution_realizes_shared_spectral_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework.established_gap_and_coherence_inputs_make_meissner_setup
      establishedGap coherenceLocalSetup coherenceCalculation localSetup
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.compatible_gap_and_screening_calculations_establish_screening
        framework.toSelfConsistentSpectralGapContext establishedGap
        (framework
          |>.established_gap_is_admissible_for_bcs_transverse_response_setup
            coherenceLocalSetup coherenceCalculation localSetup)
        (framework
          |>.bcs_response_calculation_realizes_shared_induced_current
            meissnerSetup calculation)
        (framework
          |>.bcs_field_expulsion_realizes_shared_interpretation_bridge
            interpretation)

theorem
    gap_supported_bcs_response_exhibits_nonvacuous_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.ZeroTemperatureGapSetup)
    (gapCalculation : framework.ZeroTemperatureGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (coherenceLocalSetup : framework.CoherenceFactorLocalSetup)
    (coherenceCalculation : framework.CoherenceFactorCalculation)
    (localSetup : framework.MeissnerLocalSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.NonvacuousGapSupportedTransverseMeissnerScreeningAt
        framework.toSelfConsistentSpectralGapContext
          framework.selfConsistentSpectralGapModel
            framework.meissnerScreeningModel := by
  have establishedGap :=
    framework.zero_temperature_solution_realizes_shared_spectral_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework.established_gap_and_coherence_inputs_make_meissner_setup
      establishedGap coherenceLocalSetup coherenceCalculation localSetup
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.compatible_gap_and_screening_calculations_exhibit_nonvacuous_gap_supported_screening
        framework.toSelfConsistentSpectralGapContext establishedGap
        (framework
          |>.established_gap_is_admissible_for_bcs_transverse_response_setup
            coherenceLocalSetup coherenceCalculation localSetup)
        (framework
          |>.bcs_response_calculation_realizes_shared_induced_current
            meissnerSetup calculation)
        (framework
          |>.bcs_field_expulsion_realizes_shared_interpretation_bridge
            interpretation)

/--
BCS's variational gap and later transverse-current mechanism are joined by
their actual coherence-factor/London-current calculation, retaining the
printed gap, quasiparticle, pair-breaking, and Meissner formulas.
-/
theorem
    variational_gap_and_coherence_london_response_realize_source_sensitive_meissner_screening
    (framework : SuperconductivityFramework T)
    (source : framework.bcsTransverseMeissnerScreeningDerivationObtains
      .coherenceFactorParamagneticDiamagneticLongWavelengthResponse) :
    framework.toTransverseMeissnerScreeningContext
      |>.SourceSensitiveGapSupportedTransverseMeissnerScreeningAt
        framework.toSelfConsistentSpectralGapContext
          framework.selfConsistentSpectralGapModel
            framework.meissnerScreeningModel
              .coherentVariationalPairingGapAndPairBreakingSpectrum
              framework.BCSSelfConsistentSpectralGapDerivationObtains
              .coherenceFactorParamagneticDiamagneticLongWavelengthResponse
              framework.bcsTransverseMeissnerScreeningDerivationObtains
              .variationalGapCaseIICoherenceLondonCurrentsAndFieldExpulsion
              framework.bcsGapMeissnerHandoffDerivationObtains := by
  have sources :=
    framework.bcs_source_derivation_realizes_source_gap_and_screening_explanations
      source
  rcases source with
    ⟨gapSetup, gapCalculation, gapInterpretation, coherenceLocalSetup,
      coherenceCalculation, localSetup, calculation, interpretation⟩
  have sourceRealized :
      framework.bcsTransverseMeissnerScreeningDerivationObtains
        .coherenceFactorParamagneticDiamagneticLongWavelengthResponse :=
    ⟨gapSetup, gapCalculation, gapInterpretation, coherenceLocalSetup,
      coherenceCalculation, localSetup, calculation, interpretation⟩
  have establishedGap :=
    framework.zero_temperature_solution_realizes_shared_spectral_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework.established_gap_and_coherence_inputs_make_meissner_setup
      establishedGap coherenceLocalSetup coherenceCalculation localSetup
  have response := calculation meissnerSetup
  have ordinary :=
    framework
      |>.gap_supported_bcs_response_exhibits_nonvacuous_shared_transverse_meissner_screening
        gapSetup gapCalculation gapInterpretation coherenceLocalSetup
          coherenceCalculation localSetup calculation interpretation
  have handoff :
      framework.bcsGapMeissnerHandoffDerivationObtains
        .variationalGapCaseIICoherenceLondonCurrentsAndFieldExpulsion :=
    ⟨⟨gapSetup, gapCalculation, gapInterpretation⟩,
      sourceRealized,
      framework.zero_temperature_calculation_retains_equation_two_forty_formula
        gapSetup gapCalculation,
      framework.zero_temperature_calculation_retains_equation_two_fifty_formula
        gapSetup gapCalculation,
      framework
        |>.zero_temperature_calculation_retains_equation_two_forty_nine_threshold
          gapSetup gapCalculation,
      meissnerSetup.2.1, meissnerSetup.2.2,
      framework
        |>.electromagnetic_response_calculation_retains_printed_long_wavelength_formula_package
          meissnerSetup calculation,
      response.2.2.1, response.2.2.2.1,
      interpretation response.2.1⟩
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_gap_screening_composition
        framework.toSelfConsistentSpectralGapContext
          .coherentVariationalPairingGapAndPairBreakingSpectrum
          framework.BCSSelfConsistentSpectralGapDerivationObtains
          .coherenceFactorParamagneticDiamagneticLongWavelengthResponse
          framework.bcsTransverseMeissnerScreeningDerivationObtains
          .variationalGapCaseIICoherenceLondonCurrentsAndFieldExpulsion
          framework.bcsGapMeissnerHandoffDerivationObtains
          ordinary sources.1 sources.2 handoff

theorem bcs_screening_model_inputs_establish_theory_model_grounding
    (framework : SuperconductivityFramework T)
    (represented :
      framework.systemDescribedBy
        framework.superconductingMetal framework.pairedGroundState)
    (setup : framework.MeissnerSetup) :
    framework.toTransverseMeissnerScreeningContext.TheoryModelGroundingAt
      framework.toTransverseMeissnerScreeningInterpretation
      .weakCouplingElectrodynamics framework.superconductingMetal
        framework.meissnerScreeningModel := by
  apply
    framework.toTransverseMeissnerScreeningContext
      |>.theory_model_inputs_establish_grounding
        framework.toTransverseMeissnerScreeningInterpretation
  · exact
      framework.bcs_meissner_setup_realizes_shared_transverse_response_setup
        setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, represented⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem bcs_response_establishes_grounded_shared_meissner_screening
    (framework : SuperconductivityFramework T)
    (represented :
      framework.systemDescribedBy
        framework.superconductingMetal framework.pairedGroundState)
    (setup : framework.MeissnerSetup)
    (calculation : framework.ElectromagneticResponseCalculation)
    (interpretation : framework.MeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.TheoryModelGroundedTransverseMeissnerScreeningAt
        framework.toTransverseMeissnerScreeningInterpretation
        .weakCouplingElectrodynamics framework.superconductingMetal
          framework.meissnerScreeningModel :=
  framework.toTransverseMeissnerScreeningContext
    |>.established_screening_and_grounding_establish_grounded_screening
      framework.toTransverseMeissnerScreeningInterpretation
      .weakCouplingElectrodynamics framework.superconductingMetal
      framework.meissnerScreeningModel
      (framework
        |>.bcs_response_realizes_shared_transverse_meissner_screening
          setup calculation interpretation)
      (framework
        |>.bcs_screening_model_inputs_establish_theory_model_grounding
          represented setup)

theorem grounded_bcs_screening_transfers_every_shared_claim
    (framework : SuperconductivityFramework T)
    (grounded :
      framework.toTransverseMeissnerScreeningContext
        |>.TheoryModelGroundedTransverseMeissnerScreeningAt
          framework.toTransverseMeissnerScreeningInterpretation
          .weakCouplingElectrodynamics framework.superconductingMetal
            framework.meissnerScreeningModel) :
    ∀ claim : TransverseMeissnerScreeningClaim,
      (framework.toTransverseMeissnerScreeningContext
        |>.toTheoryModelContext
          framework.toTransverseMeissnerScreeningInterpretation
        |>.theoryEntails
          (TransverseMeissnerScreeningContext.screeningTheoryAt
            BCSMeissnerTheory.weakCouplingElectrodynamics
              framework.meissnerScreeningModel)
          claim ()) ∧
        (framework.toTransverseMeissnerScreeningContext
          |>.toTheoryModelContext
            framework.toTransverseMeissnerScreeningInterpretation
          |>.trueIn
            (TransverseMeissnerScreeningContext.screeningWorldAt
              framework.superconductingMetal
                framework.meissnerScreeningModel)
            claim ()) :=
  framework.toTransverseMeissnerScreeningContext
    |>.grounded_screening_transfers_all_claims_to_theory_and_world grounded

def ApproximationScope
    (framework : SuperconductivityFramework T) : Prop :=
  framework.idealizedModelIn framework.weakCouplingRegime ∧
    framework.anisotropyNeglectedIn framework.weakCouplingRegime ∧
      framework.constantMatrixElementApproximationIn
          framework.weakCouplingRegime ∧
        ¬framework.stateDependentInteractionRegionIncludedIn
            framework.weakCouplingRegime ∧
          ¬framework.repulsiveInteractionOutsidePhononShellIncludedIn
              framework.weakCouplingRegime ∧
            ¬framework.diagonalSelfEnergyShiftCalculatedFor
                framework.superconductingMetal ∧
              framework.omittedNonzeroPairMomentumTermsPerturbative
                  framework.reducedPairHamiltonian
                    framework.weakCouplingRegime ∧
                ¬framework.higherOrderPhononInteractionsIncludedIn
                    framework.weakCouplingRegime ∧
                  ¬framework.transportPropertiesCalculatedFor
                      framework.superconductingMetal ∧
                    ¬framework.impurityCoherenceCorrectionCompletedFor
                        framework.superconductingMetal ∧
                      ¬framework.paramagneticSusceptibilityCalculatedFor
                          framework.superconductingMetal ∧
                        ¬framework.strongCouplingExactnessProvedFor
                            framework.reducedPairHamiltonian ∧
                          ¬framework.variationalGroundStateExactnessProvedFor
                            framework.pairedGroundState
                              framework.reducedPairHamiltonian

def UnresolvedExtensionsResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ApproximationScope

theorem approximation_scope_preserves_unresolved_extensions
    (framework : SuperconductivityFramework T)
    (scope : framework.ApproximationScope) :
    framework.UnresolvedExtensionsResult :=
  scope

namespace Countermodels

/-!
The zero-temperature boundary keeps the quantities actually occurring in
equations (2.40), (2.49), and (2.50): the positive density of states,
attractive matrix element, phonon cutoff, gap, normal-state energy,
quasiparticle energy, and pair-breaking threshold. A named physical output
can therefore satisfy its domain while a displayed value equation fails.
-/
structure ZeroTemperatureFormulaReadout where
  densityOfStatesAtFermiValue : Real
  pairingMatrixElementValue : Real
  phononCutoffValue : Real
  gapMagnitudeValue : Real
  normalEnergyRelativeToFermiValue : Real
  quasiparticleEnergyValue : Real
  pairBreakingThresholdValue : Real

def ZeroTemperatureFormulaReadout.NamedNontrivialGap
    (readout : ZeroTemperatureFormulaReadout) : Prop :=
  0 < readout.densityOfStatesAtFermiValue ∧
    0 < readout.pairingMatrixElementValue ∧
      0 < readout.phononCutoffValue ∧
        0 < readout.gapMagnitudeValue

def ZeroTemperatureFormulaReadout.EquationTwoFortyGapValue
    (readout : ZeroTemperatureFormulaReadout) : Prop :=
  readout.gapMagnitudeValue =
    readout.phononCutoffValue /
      Real.sinh
        (1 /
          (readout.densityOfStatesAtFermiValue *
            readout.pairingMatrixElementValue))

noncomputable def namedGapWithoutEquationTwoForty :
    ZeroTemperatureFormulaReadout where
  densityOfStatesAtFermiValue := 1
  pairingMatrixElementValue := 1
  phononCutoffValue := Real.sinh 1 ^ 2 + 1
  gapMagnitudeValue := 1
  normalEnergyRelativeToFermiValue := 0
  quasiparticleEnergyValue := 1
  pairBreakingThresholdValue := 2

/-- A named nontrivial gap solution does not itself retain BCS equation
(2.40)'s displayed value formula. -/
theorem named_nontrivial_gap_does_not_supply_equation_two_forty_formula :
    namedGapWithoutEquationTwoForty.NamedNontrivialGap ∧
      ¬namedGapWithoutEquationTwoForty.EquationTwoFortyGapValue := by
  constructor
  · norm_num [ZeroTemperatureFormulaReadout.NamedNontrivialGap,
      namedGapWithoutEquationTwoForty]
    nlinarith [sq_nonneg (Real.sinh 1)]
  · intro formula
    norm_num [ZeroTemperatureFormulaReadout.EquationTwoFortyGapValue,
      namedGapWithoutEquationTwoForty] at formula
    by_cases nonzero : Real.sinh 1 = 0
    · simp [nonzero] at formula
    · field_simp [nonzero] at formula
      nlinarith [sq_nonneg (Real.sinh 1 - (1 / 2 : Real))]

def ZeroTemperatureFormulaReadout.NamedQuasiparticleDispersion
    (readout : ZeroTemperatureFormulaReadout) : Prop :=
  0 < readout.gapMagnitudeValue ∧
    0 < readout.quasiparticleEnergyValue

def ZeroTemperatureFormulaReadout.EquationTwoFiftyDispersionValue
    (readout : ZeroTemperatureFormulaReadout) : Prop :=
  readout.quasiparticleEnergyValue =
    Real.sqrt
      (readout.normalEnergyRelativeToFermiValue ^ 2 +
        readout.gapMagnitudeValue ^ 2)

def namedDispersionWithoutEquationTwoFifty :
    ZeroTemperatureFormulaReadout where
  densityOfStatesAtFermiValue := 1
  pairingMatrixElementValue := 1
  phononCutoffValue := 1
  gapMagnitudeValue := 1
  normalEnergyRelativeToFermiValue := 0
  quasiparticleEnergyValue := 2
  pairBreakingThresholdValue := 2

/-- A named quasiparticle-dispersion predicate does not itself retain BCS
equation (2.50)'s square-root energy formula. -/
theorem named_dispersion_does_not_supply_equation_two_fifty_formula :
    namedDispersionWithoutEquationTwoFifty.NamedQuasiparticleDispersion ∧
      ¬namedDispersionWithoutEquationTwoFifty.EquationTwoFiftyDispersionValue := by
  norm_num [ZeroTemperatureFormulaReadout.NamedQuasiparticleDispersion,
    ZeroTemperatureFormulaReadout.EquationTwoFiftyDispersionValue,
    namedDispersionWithoutEquationTwoFifty]

def ZeroTemperatureFormulaReadout.NamedPairBreakingThreshold
    (readout : ZeroTemperatureFormulaReadout) : Prop :=
  0 < readout.gapMagnitudeValue ∧
    0 < readout.pairBreakingThresholdValue

def ZeroTemperatureFormulaReadout.EquationTwoFortyNineThresholdValue
    (readout : ZeroTemperatureFormulaReadout) : Prop :=
  readout.pairBreakingThresholdValue =
    2 * readout.gapMagnitudeValue

/-- A genuine pair-breaking threshold must bound the energy of two selected
one-particle excitations, not merely be declared twice a gap value. -/
def ZeroTemperatureFormulaReadout.PairThresholdBoundsTwoQuasiparticles
    (readout : ZeroTemperatureFormulaReadout) : Prop :=
  readout.pairBreakingThresholdValue ≤
    2 * readout.quasiparticleEnergyValue

def namedPositiveQuasiparticleBelowClaimedThreshold :
    ZeroTemperatureFormulaReadout where
  densityOfStatesAtFermiValue := 1
  pairingMatrixElementValue := 1
  phononCutoffValue := 1
  gapMagnitudeValue := 2
  normalEnergyRelativeToFermiValue := 0
  quasiparticleEnergyValue := 1
  pairBreakingThresholdValue := 4

/-- Positive quasiparticle energy and a named threshold equal to twice the
gap allow subgap excitations unless the square-root dispersion is retained. -/
theorem named_threshold_does_not_exclude_subgap_pair_excitations :
    (namedPositiveQuasiparticleBelowClaimedThreshold.NamedQuasiparticleDispersion ∧
      namedPositiveQuasiparticleBelowClaimedThreshold.EquationTwoFortyNineThresholdValue) ∧
      ¬namedPositiveQuasiparticleBelowClaimedThreshold.PairThresholdBoundsTwoQuasiparticles := by
  norm_num [ZeroTemperatureFormulaReadout.NamedQuasiparticleDispersion,
    ZeroTemperatureFormulaReadout.EquationTwoFortyNineThresholdValue,
    ZeroTemperatureFormulaReadout.PairThresholdBoundsTwoQuasiparticles,
    namedPositiveQuasiparticleBelowClaimedThreshold]

def namedThresholdWithoutEquationTwoFortyNine :
    ZeroTemperatureFormulaReadout where
  densityOfStatesAtFermiValue := 1
  pairingMatrixElementValue := 1
  phononCutoffValue := 1
  gapMagnitudeValue := 1
  normalEnergyRelativeToFermiValue := 0
  quasiparticleEnergyValue := 1
  pairBreakingThresholdValue := 1

/-- A named pair-breaking threshold does not itself retain the selected
value equality obtained from equations (2.49)-(2.50). -/
theorem
    named_pair_breaking_does_not_supply_equation_two_forty_nine_threshold :
    namedThresholdWithoutEquationTwoFortyNine.NamedPairBreakingThreshold ∧
      ¬namedThresholdWithoutEquationTwoFortyNine.EquationTwoFortyNineThresholdValue := by
  norm_num [ZeroTemperatureFormulaReadout.NamedPairBreakingThreshold,
    ZeroTemperatureFormulaReadout.EquationTwoFortyNineThresholdValue,
    namedThresholdWithoutEquationTwoFortyNine]

structure VariationalGapReadout where
  normalStateEnergyValue : Real
  pairedStateEnergyValue : Real
  quasiparticleGapValue : Real

def VariationalGapReadout.LowersNormalStateEnergy
    (readout : VariationalGapReadout) : Prop :=
  readout.pairedStateEnergyValue < readout.normalStateEnergyValue

def VariationalGapReadout.FiniteQuasiparticleGap
    (readout : VariationalGapReadout) : Prop :=
  0 < readout.quasiparticleGapValue

def lowerEnergyWithoutGap : VariationalGapReadout where
  normalStateEnergyValue := 0
  pairedStateEnergyValue := -1
  quasiparticleGapValue := 0

theorem lower_variational_energy_does_not_by_itself_establish_a_gap :
    lowerEnergyWithoutGap.LowersNormalStateEnergy ∧
      ¬lowerEnergyWithoutGap.FiniteQuasiparticleGap := by
  norm_num [VariationalGapReadout.LowersNormalStateEnergy,
    VariationalGapReadout.FiniteQuasiparticleGap, lowerEnergyWithoutGap]

structure PairChannelReadout where
  netPairingInteractionValue : Real
  retainedPairTransitionAmplitudeValue : Real
  firstMomentumValue : Real
  secondMomentumValue : Real
  firstSpinProjectionValue : Real
  secondSpinProjectionValue : Real

def PairChannelReadout.NetAttraction
    (readout : PairChannelReadout) : Prop :=
  readout.netPairingInteractionValue < 0

def PairChannelReadout.SelectedPairChannel
    (readout : PairChannelReadout) : Prop :=
  readout.retainedPairTransitionAmplitudeValue ≠ 0 ∧
    readout.firstMomentumValue + readout.secondMomentumValue = 0 ∧
      readout.firstSpinProjectionValue + readout.secondSpinProjectionValue = 0

def netAttractionWithoutSelectedPairChannel : PairChannelReadout where
  netPairingInteractionValue := -1
  retainedPairTransitionAmplitudeValue := 0
  firstMomentumValue := 1
  secondMomentumValue := 1
  firstSpinProjectionValue := 1
  secondSpinProjectionValue := 1

theorem net_attraction_alone_does_not_supply_selected_pair_channel :
    netAttractionWithoutSelectedPairChannel.NetAttraction ∧
      netAttractionWithoutSelectedPairChannel.retainedPairTransitionAmplitudeValue = 0 ∧
        netAttractionWithoutSelectedPairChannel.firstMomentumValue +
            netAttractionWithoutSelectedPairChannel.secondMomentumValue ≠ 0 ∧
          netAttractionWithoutSelectedPairChannel.firstSpinProjectionValue +
              netAttractionWithoutSelectedPairChannel.secondSpinProjectionValue ≠ 0 ∧
            ¬netAttractionWithoutSelectedPairChannel.SelectedPairChannel := by
  norm_num [PairChannelReadout.NetAttraction,
    PairChannelReadout.SelectedPairChannel,
    netAttractionWithoutSelectedPairChannel]

structure StaticFieldResponseReadout where
  vectorPotentialComponentValue : Real
  inducedCurrentComponentValue : Real
  bulkMagneticFieldValue : Real

def StaticFieldResponseReadout.OpposingCurrent
    (readout : StaticFieldResponseReadout) : Prop :=
  readout.vectorPotentialComponentValue ≠ 0 ∧
    readout.inducedCurrentComponentValue *
      readout.vectorPotentialComponentValue < 0

def StaticFieldResponseReadout.FieldExpelled
    (readout : StaticFieldResponseReadout) : Prop :=
  readout.bulkMagneticFieldValue = 0

def opposingCurrentWithoutFieldExpulsion : StaticFieldResponseReadout where
  vectorPotentialComponentValue := 1
  inducedCurrentComponentValue := -1
  bulkMagneticFieldValue := 1

theorem opposing_current_relation_requires_field_expulsion_bridge :
    opposingCurrentWithoutFieldExpulsion.OpposingCurrent ∧
      ¬opposingCurrentWithoutFieldExpulsion.FieldExpelled := by
  norm_num [StaticFieldResponseReadout.OpposingCurrent,
    StaticFieldResponseReadout.FieldExpelled,
    opposingCurrentWithoutFieldExpulsion]

structure PersistentCurrentBarrierReadout where
  commonPairMomentumValue : Real
  freeEnergyCurvatureValue : Real
  singleElectronMomentumChangeValue : Real
  collectiveRearrangementRateValue : Real
  rarityThresholdValue : Real
  currentDecayRateValue : Real

def PersistentCurrentBarrierReadout.FixedMomentumBarrier
    (readout : PersistentCurrentBarrierReadout) : Prop :=
  readout.commonPairMomentumValue ≠ 0 ∧
    0 < readout.freeEnergyCurvatureValue ∧
      readout.singleElectronMomentumChangeValue = 0

def PersistentCurrentBarrierReadout.MacroscopicRearrangementRare
    (readout : PersistentCurrentBarrierReadout) : Prop :=
  0 < readout.rarityThresholdValue ∧
    readout.collectiveRearrangementRateValue <
      readout.rarityThresholdValue

def PersistentCurrentBarrierReadout.PersistentCurrent
    (readout : PersistentCurrentBarrierReadout) : Prop :=
  readout.currentDecayRateValue = 0

noncomputable def barrierWithoutPersistence : PersistentCurrentBarrierReadout where
  commonPairMomentumValue := 1
  freeEnergyCurvatureValue := 1
  singleElectronMomentumChangeValue := 0
  collectiveRearrangementRateValue := 1
  rarityThresholdValue := 1 / 10
  currentDecayRateValue := 1

theorem fixed_pair_momentum_barrier_does_not_by_itself_establish_persistence :
    barrierWithoutPersistence.FixedMomentumBarrier ∧
      ¬barrierWithoutPersistence.MacroscopicRearrangementRare ∧
        0 < barrierWithoutPersistence.currentDecayRateValue ∧
          ¬barrierWithoutPersistence.PersistentCurrent := by
  norm_num [PersistentCurrentBarrierReadout.FixedMomentumBarrier,
    PersistentCurrentBarrierReadout.MacroscopicRearrangementRare,
    PersistentCurrentBarrierReadout.PersistentCurrent,
    barrierWithoutPersistence]

structure EquilibriumTransportReadout where
  equilibriumResidualValue : Real
  agreementToleranceValue : Real
  transportResidualValue : Real

def EquilibriumTransportReadout.EquilibriumAgreement
    (readout : EquilibriumTransportReadout) : Prop :=
  0 < readout.agreementToleranceValue ∧
    abs readout.equilibriumResidualValue ≤
      readout.agreementToleranceValue

def EquilibriumTransportReadout.TransportCalculationCompleted
    (readout : EquilibriumTransportReadout) : Prop :=
  readout.transportResidualValue = 0

def equilibriumAgreementWithoutTransport : EquilibriumTransportReadout where
  equilibriumResidualValue := 0
  agreementToleranceValue := 1
  transportResidualValue := 1

theorem empirical_agreement_does_not_complete_transport_theory :
    equilibriumAgreementWithoutTransport.EquilibriumAgreement ∧
      ¬equilibriumAgreementWithoutTransport.TransportCalculationCompleted := by
  norm_num [EquilibriumTransportReadout.EquilibriumAgreement,
    EquilibriumTransportReadout.TransportCalculationCompleted,
    equilibriumAgreementWithoutTransport]

structure IsotopeScalingReadout where
  referenceMassValue : Real
  comparisonMassValue : Real
  referencePhononScaleValue : Real
  comparisonPhononScaleValue : Real
  referenceElectronicPairingFactorValue : Real
  comparisonElectronicPairingFactorValue : Real
  referenceTransitionTemperatureValue : Real
  comparisonTransitionTemperatureValue : Real

def IsotopeScalingReadout.PhononMassScaling
    (readout : IsotopeScalingReadout) : Prop :=
  0 < readout.referenceMassValue ∧
    0 < readout.comparisonMassValue ∧
      0 < readout.referencePhononScaleValue ∧
        0 < readout.comparisonPhononScaleValue ∧
          readout.referenceMassValue *
              readout.referencePhononScaleValue ^ 2 =
            readout.comparisonMassValue *
              readout.comparisonPhononScaleValue ^ 2

def IsotopeScalingReadout.EquationThreeTwentyNineValues
    (readout : IsotopeScalingReadout) : Prop :=
  0 < readout.referenceElectronicPairingFactorValue ∧
    0 < readout.comparisonElectronicPairingFactorValue ∧
      readout.referenceTransitionTemperatureValue =
          (57 / 50 : Real) * readout.referencePhononScaleValue *
            readout.referenceElectronicPairingFactorValue ∧
        readout.comparisonTransitionTemperatureValue =
          (57 / 50 : Real) * readout.comparisonPhononScaleValue *
            readout.comparisonElectronicPairingFactorValue

def IsotopeScalingReadout.ElectronicPairingFactorFixed
    (readout : IsotopeScalingReadout) : Prop :=
  readout.referenceElectronicPairingFactorValue =
    readout.comparisonElectronicPairingFactorValue

def IsotopeScalingReadout.TransitionTemperatureMassScaling
    (readout : IsotopeScalingReadout) : Prop :=
  readout.referenceMassValue *
      readout.referenceTransitionTemperatureValue ^ 2 =
    readout.comparisonMassValue *
      readout.comparisonTransitionTemperatureValue ^ 2

noncomputable def phononScalingWithChangedElectronicFactor : IsotopeScalingReadout where
  referenceMassValue := 1
  comparisonMassValue := 4
  referencePhononScaleValue := 2
  comparisonPhononScaleValue := 1
  referenceElectronicPairingFactorValue := 1
  comparisonElectronicPairingFactorValue := 2
  referenceTransitionTemperatureValue := 57 / 25
  comparisonTransitionTemperatureValue := 57 / 25

theorem phonon_mass_scaling_without_fixed_electronic_factor_does_not_supply_isotope_scaling :
    phononScalingWithChangedElectronicFactor.PhononMassScaling ∧
      phononScalingWithChangedElectronicFactor.EquationThreeTwentyNineValues ∧
        ¬phononScalingWithChangedElectronicFactor.ElectronicPairingFactorFixed ∧
          ¬phononScalingWithChangedElectronicFactor.TransitionTemperatureMassScaling := by
  norm_num [IsotopeScalingReadout.PhononMassScaling,
    IsotopeScalingReadout.EquationThreeTwentyNineValues,
    IsotopeScalingReadout.ElectronicPairingFactorFixed,
    IsotopeScalingReadout.TransitionTemperatureMassScaling,
    phononScalingWithChangedElectronicFactor]

end Countermodels

end SuperconductivityFramework

def gap_route_retains_weak_coupling_scope
    {T : BCSTypes} (framework : SuperconductivityFramework T) : Prop :=
  framework.ZeroTemperatureGapCalculation ∧
    framework.descriptionValidIn framework.pairedGroundState
      framework.weakCouplingRegime

def meissner_route_retains_linear_response_scope
    {T : BCSTypes} (framework : SuperconductivityFramework T) : Prop :=
  framework.ElectromagneticResponseCalculation ∧
    framework.linearResponseCalculationAt framework.electromagneticResponse
      framework.linearResponseRegime

theorem unresolved_transport_and_strong_coupling_claims_remain_open
    {T : BCSTypes} (framework : SuperconductivityFramework T) :
    framework.ApproximationScope →
      ¬framework.transportPropertiesCalculatedFor
          framework.superconductingMetal ∧
        ¬framework.strongCouplingExactnessProvedFor
          framework.reducedPairHamiltonian := by
  intro scope
  rcases scope with
    ⟨_idealized, _isotropic, _constantMatrix, _stateIndependentShell,
      _outsideRepulsion, _selfEnergy, _nonzeroMomentumTerms,
      _higherOrders, noTransport, _impurities, _susceptibility,
      noStrongCouplingProof, _groundStateExactness⟩
  exact ⟨noTransport, noStrongCouplingProof⟩

namespace ActualResponseControls

open Filter Topology SpatialCurrentResponse

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local simp] Matrix.cons_val_two

def responseTestTypes : BCSTypes :=
  { LongWavelengthMeissnerFormulaReadout.Countermodels.longWavelengthFormulaTestTypes with
    Temperature := Fin 3 }

/-- A local calibration control, not a solution of the microscopic gap equation. -/
def gapCurve (inverseTemperature : Real) : Real := 1 - inverseTemperature⁻¹

theorem gap_curve_has_actual_derivative_at_two :
    HasDerivAt gapCurve (1 / 4) 2 := by
  convert (hasDerivAt_const (2 : Real) (1 : Real)).sub
    (hasDerivAt_inv (x := (2 : Real)) (by norm_num)) using 1
  norm_num [gapCurve]

theorem gap_curve_has_distinct_zero_temperature_limit :
    Tendsto gapCurve atTop (nhds 1) := by
  simpa [gapCurve] using
    (tendsto_const_nhds.sub (tendsto_inv_atTop_zero :
      Tendsto (fun beta : Real => beta⁻¹) atTop (nhds 0)))

def probe : Amplitude := ![1, Complex.I, 0]

def direction : Wavevector := ![0, 0, 1]

theorem direction_is_nonzero : direction ≠ 0 := by
  intro zero
  have component := congrFun zero 2
  norm_num [direction] at component

theorem probe_is_nonzero : probe ≠ 0 := by
  intro zero
  have component := congrFun zero 0
  norm_num [probe] at component

theorem probe_is_transverse : Transverse direction probe := by
  norm_num [Transverse, complexWavevector, dotProduct, Fin.sum_univ_three, direction, probe]

def responseReadout : LongWavelengthMeissnerFormulaReadout responseTestTypes where
  response := ()
  inducedCurrent := ()
  paramagneticCurrent := ()
  diamagneticCurrent := ()
  vectorPotential := ()
  system := ()
  selectedTemperature := (1 : Fin 3)
  zeroTemperature := (0 : Fin 3)
  criticalTemperature := (2 : Fin 3)
  numberDensityValue := 1
  electronChargeValue := 1
  electronMassValue := 1
  lightSpeedValue := 1
  gapMagnitudeValue := 1 / 2
  inverseTemperatureValue := 2
  gapAtInverseTemperature := gapCurve
  zeroTemperatureLondonConstantValue := 1
  temperatureDependentLondonConstantValue := 2
  vectorPotentialComponentValue := 1
  paramagneticCurrentComponentValue := 1 / 2
  diamagneticCurrentComponentValue := -1
  totalCurrentComponentValue := -1 / 2
  zeroTemperatureLondonRatioValue := 1
  criticalTemperatureLondonRatioValue := 0
  gaplessLimitGapMagnitudeValue := 0
  gaplessParamagneticCurrentComponentValue := 1
  gaplessTotalCurrentComponentValue := 0
  wavevectorDirection := direction
  vectorPotentialAmplitude := probe
  paramagneticKernelAt := fun _ => scalarKernel (1 / 2)

theorem actual_response_has_the_transverse_paramagnetic_limit :
    responseReadout.SpatialTransverseParamagneticLimitAt := by
  refine ⟨direction_is_nonzero, probe_is_nonzero, probe_is_transverse, ?_, ?_, ?_⟩
  · norm_num [responseReadout, probe]
  · norm_num [responseReadout]
  · norm_num [responseReadout,
      LongWavelengthMeissnerFormulaReadout.diamagneticCoefficient,
      scalar_kernel_current]

theorem actual_response_obeys_the_temperature_derivative_formula :
    responseReadout.EquationFiveTwentyFiveLondonConstantFormulaAt := by
  refine ⟨gap_curve_has_actual_derivative_at_two.differentiableAt, ?_, ?_⟩
  · norm_num [responseReadout, gapCurve]
  · simp only [responseReadout,
      LongWavelengthMeissnerFormulaReadout.gapDerivativeWithRespectToInverseTemperatureValue,
      gap_curve_has_actual_derivative_at_two.deriv]
    norm_num

theorem actual_response_retains_the_full_formula_package :
    responseReadout.SourceFormulaAt := by
  refine ⟨?_, ?_, actual_response_obeys_the_temperature_derivative_formula,
    ?_, ?_, ?_, actual_response_has_the_transverse_paramagnetic_limit⟩
  all_goals norm_num [responseReadout,
    LongWavelengthMeissnerFormulaReadout.FormulaDomainAt,
    LongWavelengthMeissnerFormulaReadout.EquationFiveTwentyTwoParamagneticFormulaAt,
    LongWavelengthMeissnerFormulaReadout.EquationFiveTwentySixTotalCurrentFormulaAt,
    LongWavelengthMeissnerFormulaReadout.EquationsFiveTwentySevenEndpointRatioFormulaAt,
    LongWavelengthMeissnerFormulaReadout.EquationsFiveTwentyEightAndTwentyNineGaplessFormulaAt]

theorem actual_response_has_a_nonzero_london_limit :
    responseReadout.toSpatialResponseFamily.NonvacuousTransverseLondonLimitAt
      responseReadout.londonStiffness :=
  responseReadout.source_formula_exhibits_actual_transverse_london_limit
    actual_response_retains_the_full_formula_package

theorem finite_temperature_gap_is_not_the_zero_temperature_gap :
    responseReadout.SourceFormulaAt ∧ Tendsto gapCurve atTop (nhds 1) ∧
      responseReadout.gapMagnitudeValue ≠ 1 := by
  exact ⟨actual_response_retains_the_full_formula_package,
    gap_curve_has_distinct_zero_temperature_limit, by norm_num [responseReadout]⟩

def frozenGapReadout :=
  { responseReadout with gapAtInverseTemperature := fun _ => (1 / 2 : Real) }

theorem matching_gap_value_does_not_supply_the_london_derivative_formula :
    frozenGapReadout.FormulaDomainAt ∧
      frozenGapReadout.gapAtInverseTemperature frozenGapReadout.inverseTemperatureValue =
        frozenGapReadout.gapMagnitudeValue ∧
      frozenGapReadout.toSpatialResponseFamily.NonvacuousTransverseLondonLimitAt
        frozenGapReadout.londonStiffness ∧
      ¬frozenGapReadout.EquationFiveTwentyFiveLondonConstantFormulaAt := by
  refine ⟨?_, rfl, actual_response_has_a_nonzero_london_limit, ?_⟩
  · norm_num [LongWavelengthMeissnerFormulaReadout.FormulaDomainAt,
      frozenGapReadout, responseReadout]
  · intro formula
    have equality := formula.2.2
    norm_num [frozenGapReadout, responseReadout,
      LongWavelengthMeissnerFormulaReadout.gapDerivativeWithRespectToInverseTemperatureValue]
      at equality

theorem london_limit_does_not_establish_longitudinal_gauge_restoration :
    responseReadout.toSpatialResponseFamily.NonvacuousTransverseLondonLimitAt
      responseReadout.londonStiffness ∧
      ¬GaugeInvariantAt (responseReadout.toSpatialResponseFamily.kernelAt 1) direction := by
  refine ⟨actual_response_has_a_nonzero_london_limit, ?_⟩
  intro invariant
  have ward := gauge_invariance_implies_ward_contraction _ _ invariant
  have component := congrFun ward 2
  norm_num [WardContractionAt,
    LongWavelengthMeissnerFormulaReadout.toSpatialResponseFamily,
    LongWavelengthMeissnerFormulaReadout.diamagneticCoefficient,
    responseReadout, scalarKernel, complexWavevector, direction,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] at component

/-- A normal-state-like q^2 response can oppose every nonzero finite probe
without a Meissner London coefficient. No microscopic metal is constructed. -/
def normalResponseFamily : RadialFamily where
  direction := direction
  probe := probe
  kernelAt := fun radius => Matrix.diagonal
    ![(-radius ^ 2 : Complex), (-radius ^ 2 : Complex), 0]

theorem normal_response_current_is_computed (radius : Real) :
    normalResponseFamily.currentAt radius = (-radius ^ 2 : Complex) • probe := by
  funext index
  fin_cases index <;>
    simp [RadialFamily.currentAt, normalResponseFamily, probe, Matrix.mulVec,
      dotProduct, Matrix.diagonal_apply]

theorem normal_response_is_gauge_invariant_at_finite_wavevector (radius : Real) :
    GaugeInvariantAt (normalResponseFamily.kernelAt radius) (radius • direction) := by
  apply ward_contraction_implies_gauge_invariance
  unfold WardContractionAt
  funext index
  fin_cases index <;>
    simp [normalResponseFamily, complexWavevector, direction, Matrix.mulVec,
      dotProduct, Matrix.diagonal_apply]

theorem normal_finite_wavevector_current_opposes_the_probe
    (radius : Real) (positive : 0 < radius) :
    (normalResponseFamily.modeAt radius).NonvacuousTransverseResponseAt := by
  have current : (normalResponseFamily.modeAt radius).current =
      (-radius ^ 2 : Complex) • probe := normal_response_current_is_computed radius
  refine ⟨?_, probe_is_nonzero, ?_, ?_, ?_⟩
  · intro zero
    have component := congrFun zero 2
    simp [RadialFamily.modeAt, normalResponseFamily, direction] at component
    linarith
  · norm_num [Transverse, complexWavevector, RadialFamily.modeAt,
      normalResponseFamily, direction, probe, dotProduct, Fin.sum_univ_three]
  · rw [current]
    norm_num [Transverse, complexWavevector, RadialFamily.modeAt,
      normalResponseFamily, direction, probe, dotProduct, Fin.sum_univ_three]
  · rw [current]
    change responsePairing probe ((-radius ^ 2 : Complex) • probe) < 0
    calc
      _ = -(radius ^ 2) * squaredAmplitude probe := by
        have coefficient : (-radius ^ 2 : Complex) =
            ((-(radius ^ 2) : Real) : Complex) := by
          simp only [Complex.ofReal_neg, Complex.ofReal_pow]
        rw [coefficient]
        exact response_pairing_real_multiple (-(radius ^ 2)) probe
      _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos positive))
        (squared_amplitude_positive probe probe_is_nonzero)

theorem normal_response_has_vanishing_current_limit :
    Tendsto normalResponseFamily.currentAt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have continuous : Continuous (fun radius : Real => (-radius ^ 2 : Complex) • probe) := by
    fun_prop
  have limit : Tendsto (fun radius : Real => (-radius ^ 2 : Complex) • probe)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((-(0 : Real) ^ 2 : Complex) • probe)) :=
    (continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have currents : normalResponseFamily.currentAt =
      (fun radius : Real => (-radius ^ 2 : Complex) • probe) :=
    funext normal_response_current_is_computed
  rw [currents]
  simpa using limit

theorem finite_wavevector_opposition_does_not_supply_a_london_limit :
    (∀ radius : Real, 0 < radius ->
      (normalResponseFamily.modeAt radius).NonvacuousTransverseResponseAt) ∧
      ∀ stiffness : Real, ¬normalResponseFamily.NonvacuousTransverseLondonLimitAt stiffness :=
  ⟨normal_finite_wavevector_current_opposes_the_probe,
    fun stiffness => normalResponseFamily.vanishing_current_limit_excludes_london_response
      stiffness normal_response_has_vanishing_current_limit⟩

end

end ActualResponseControls

end PhysicsLogic.Papers.BardeenCooperSchrieffer1957
