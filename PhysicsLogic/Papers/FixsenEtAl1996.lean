import PhysicsLogic.Framework.CalibratedResidualBackgroundDetection
import PhysicsLogic.Philosophy.OperationalValue
import PhysicsLogic.Paradigm.UncertaintyAssessment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Fixsen et al. 1996

This module parses D. J. Fixsen et al.'s *The Cosmic Microwave Background
Spectrum from the Full COBE FIRAS Data Set*. It separates instrument and data
reduction, spatial component separation, robustness across Galactic models
and cuts, calibrated monopole detection, blackbody fitting, temperature-scale
cross-checks, dipole analysis, distortion limits, and the imported
cosmological energy-release interpretation.

The interferometry, calibration, covariance, template, Planck, dipole, and
distortion calculations remain explicit proposition-valued inputs. Lean
checks their logical composition and the independent realization of
calibrated residual-background detection.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FixsenEtAl1996

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.OperationalValue
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.UncertaintyAssessment

universe
  uDescription uInstrument uObservation uReference uRawSignal uBackground
  uContaminants uCheckSuite uUncertainty uSpectrum uTemperature uDipole
  uDistortion uEnergyRelease uRegime uFrequency

inductive FixsenTheory where
  | calibratedDifferentialSpectrophotometry

inductive FixsenWorld where
  | fullMissionMicrowaveSky

structure FixsenTypes where
  Description : Type uDescription
  Instrument : Type uInstrument
  Observation : Type uObservation
  Reference : Type uReference
  RawSignal : Type uRawSignal
  Background : Type uBackground
  Contaminants : Type uContaminants
  CheckSuite : Type uCheckSuite
  Uncertainty : Type uUncertainty
  Spectrum : Type uSpectrum
  Frequency : Type uFrequency
  Temperature : Type uTemperature
  Dipole : Type uDipole
  Distortion : Type uDistortion
  EnergyRelease : Type uEnergyRelease
  Regime : Type uRegime

/--
Fixsen et al. Section 6, equations (3)-(7), read as one selected
frequency-indexed scalar package. The surrounding fit, spectral derivatives,
and optical-depth integral remain imported paper-local physics; Lean retains
the printed formulas rather than replacing them by blackbody or distortion
labels.
-/
structure CosmicSpectrumFormulaReadout
    (Frequency : Type uFrequency) (Distortion : Type uDistortion) where
  selectedFitFrequency : Frequency
  selectedGenericDistortion : Distortion
  frequencyInFitAt : Frequency -> Prop
  frequencyValueAt : Frequency -> Real
  monopoleIntensityValueAt : Frequency -> Real
  planckIntensityValueAt : Frequency -> Real
  planckTemperatureDerivativeValueAt : Frequency -> Real
  galacticTemplateValueAt : Frequency -> Real
  genericDistortionDerivativeValueAt : Frequency -> Real
  boseEinsteinSpectrumValueAt : Frequency -> Real
  chemicalPotentialDerivativeValueAt : Frequency -> Real
  comptonDistortionDerivativeValueAt : Frequency -> Real
  referenceTemperatureValue : Real
  temperatureShiftValue : Real
  galacticAmplitudeValue : Real
  genericDistortionParameterValue : Real
  chemicalPotentialValue : Real
  comptonParameterValue : Real
  planckConstantValue : Real
  speedOfLightValue : Real
  boltzmannConstantValue : Real
  electronMassValue : Real
  electronTemperatureValueAtOpticalDepth : Real -> Real
  photonTemperatureValueAtOpticalDepth : Real -> Real
  opticalDepthIntegral : (Real -> Real) -> Real

namespace CosmicSpectrumFormulaReadout

variable {Frequency : Type uFrequency} {Distortion : Type uDistortion}

/-- The paper's `x = h c nu / (k T)` at the selected reference temperature. -/
noncomputable def DimensionlessFrequencyAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion)
    (frequency : Frequency) : Real :=
  readout.planckConstantValue * readout.speedOfLightValue *
      readout.frequencyValueAt frequency /
    (readout.boltzmannConstantValue * readout.referenceTemperatureValue)

/--
Equations (4), (5), and (7) divide by source denominators. The selected FIRAS
frequency domain is nonempty and carries positive physical constants,
positive frequency, and explicit nonvanishing denominator conditions.
-/
def FormulaDomainAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  0 < readout.planckConstantValue /\
    0 < readout.speedOfLightValue /\
      0 < readout.boltzmannConstantValue /\
        0 < readout.electronMassValue /\
          0 < readout.referenceTemperatureValue /\
            readout.frequencyInFitAt readout.selectedFitFrequency /\
              forall frequency,
                readout.frequencyInFitAt frequency ->
                  0 < readout.frequencyValueAt frequency /\
                    readout.DimensionlessFrequencyAt frequency ≠ 0 /\
                      Real.exp
                          (readout.DimensionlessFrequencyAt frequency +
                            readout.chemicalPotentialValue) - 1 ≠ 0 /\
                        Real.sinh
                            (readout.DimensionlessFrequencyAt frequency / 2) ≠
                          0

/--
Section 6, equation (3):
`I_0(nu) = B_nu(T_0) + Delta T (partial B_nu / partial T)
  + G_0 g(nu) + p (partial S_c / partial p)`.
-/
def EquationThreeLinearFitAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  forall frequency,
    readout.frequencyInFitAt frequency ->
      readout.monopoleIntensityValueAt frequency =
        readout.planckIntensityValueAt frequency +
          readout.temperatureShiftValue *
            readout.planckTemperatureDerivativeValueAt frequency +
          readout.galacticAmplitudeValue *
            readout.galacticTemplateValueAt frequency +
          readout.genericDistortionParameterValue *
            readout.genericDistortionDerivativeValueAt frequency

/--
Section 6.2, equation (4):
`S_mu(nu; T, mu) = 2 h c^2 nu^3 / (exp(x + mu) - 1)`.
-/
noncomputable def EquationFourBoseEinsteinAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  forall frequency,
    readout.frequencyInFitAt frequency ->
      readout.boseEinsteinSpectrumValueAt frequency =
        (2 * readout.planckConstantValue *
            readout.speedOfLightValue ^ 2 *
              readout.frequencyValueAt frequency ^ 3) /
          (Real.exp
              (readout.DimensionlessFrequencyAt frequency +
                readout.chemicalPotentialValue) - 1)

/--
Section 6.2, equation (5), the derivative of equation (4):
`partial S_mu / partial mu = (-T_0 / x) (partial B_nu / partial T)`.
-/
noncomputable def EquationFiveChemicalPotentialDerivativeAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  forall frequency,
    readout.frequencyInFitAt frequency ->
      readout.chemicalPotentialDerivativeValueAt frequency =
        (-readout.referenceTemperatureValue /
            readout.DimensionlessFrequencyAt frequency) *
          readout.planckTemperatureDerivativeValueAt frequency

/--
Section 6.3, equation (6):
`y = integral k (T_e - T_gamma) / (m_e c^2) d tau_e`.
-/
def EquationSixComptonParameterAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  readout.comptonParameterValue =
    readout.opticalDepthIntegral fun opticalDepth =>
      readout.boltzmannConstantValue *
          (readout.electronTemperatureValueAtOpticalDepth opticalDepth -
            readout.photonTemperatureValueAtOpticalDepth opticalDepth) /
        (readout.electronMassValue * readout.speedOfLightValue ^ 2)

/--
Section 6.3, equation (7):
`partial S_y / partial y =
  T_0 (x coth(x / 2) - 4) (partial B_nu / partial T)`.
The quotient `cosh / sinh` keeps the printed coth factor explicit.
-/
noncomputable def EquationSevenComptonDistortionAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  forall frequency,
    readout.frequencyInFitAt frequency ->
      readout.comptonDistortionDerivativeValueAt frequency =
        readout.referenceTemperatureValue *
          (readout.DimensionlessFrequencyAt frequency *
              (Real.cosh
                  (readout.DimensionlessFrequencyAt frequency / 2) /
                Real.sinh
                  (readout.DimensionlessFrequencyAt frequency / 2)) -
            4) *
          readout.planckTemperatureDerivativeValueAt frequency

def LinearFitSourceFormulaAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  readout.FormulaDomainAt /\ readout.EquationThreeLinearFitAt

def DistortionSourceFormulaAt
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourBoseEinsteinAt /\
      readout.EquationFiveChemicalPotentialDerivativeAt /\
        readout.EquationSixComptonParameterAt /\
          readout.EquationSevenComptonDistortionAt

/-- The selected blackbody package retains Fixsen et al.'s linear fit. -/
theorem linear_fit_source_formula_retains_equation_three
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion)
    (formula : readout.LinearFitSourceFormulaAt) :
    readout.EquationThreeLinearFitAt :=
  formula.2

/-- The selected distortion package retains all formulas from equations (4)-(7). -/
theorem distortion_source_formula_retains_equations_four_through_seven
    (readout : CosmicSpectrumFormulaReadout Frequency Distortion)
    (formula : readout.DistortionSourceFormulaAt) :
    readout.EquationFourBoseEinsteinAt /\
      readout.EquationFiveChemicalPotentialDerivativeAt /\
        readout.EquationSixComptonParameterAt /\
          readout.EquationSevenComptonDistortionAt :=
  formula.2

namespace Countermodels

def wrongNamedCosmicSpectrumFormula :
    CosmicSpectrumFormulaReadout Unit Unit where
  selectedFitFrequency := ()
  selectedGenericDistortion := ()
  frequencyInFitAt := fun _ => True
  frequencyValueAt := fun _ => 1
  monopoleIntensityValueAt := fun _ => 1
  planckIntensityValueAt := fun _ => 0
  planckTemperatureDerivativeValueAt := fun _ => 0
  galacticTemplateValueAt := fun _ => 0
  genericDistortionDerivativeValueAt := fun _ => 0
  boseEinsteinSpectrumValueAt := fun _ => 0
  chemicalPotentialDerivativeValueAt := fun _ => 0
  comptonDistortionDerivativeValueAt := fun _ => 0
  referenceTemperatureValue := 1
  temperatureShiftValue := 0
  galacticAmplitudeValue := 0
  genericDistortionParameterValue := 0
  chemicalPotentialValue := 0
  comptonParameterValue := 1
  planckConstantValue := 1
  speedOfLightValue := 1
  boltzmannConstantValue := 1
  electronMassValue := 1
  electronTemperatureValueAtOpticalDepth := fun _ => 0
  photonTemperatureValueAtOpticalDepth := fun _ => 0
  opticalDepthIntegral := fun _ => 0

def NamedBlackbodyFitAt
    (readout : CosmicSpectrumFormulaReadout Unit Unit) : Prop :=
  readout.FormulaDomainAt

def NamedDistortionLimitAt
    (readout : CosmicSpectrumFormulaReadout Unit Unit) : Prop :=
  readout.FormulaDomainAt

/--
A named blackbody fit does not supply equation (3): this readout keeps the
name true while its selected monopole value differs from every right-hand
term.
-/
theorem named_blackbody_fit_does_not_supply_equation_three :
    NamedBlackbodyFitAt wrongNamedCosmicSpectrumFormula /\
      Not wrongNamedCosmicSpectrumFormula.LinearFitSourceFormulaAt := by
  constructor
  · have expPositive : 1 < Real.exp (1 : Real) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    have expNonzero : Real.exp (1 : Real) - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr expPositive)
    have sinhNonzero : Real.sinh ((1 : Real) / 2) ≠ 0 := by
      rw [Real.sinh_eq]
      intro zero
      have exps :
          Real.exp ((1 : Real) / 2) = Real.exp (-(1 / 2 : Real)) := by
        linarith
      have arguments : (1 / 2 : Real) = -(1 / 2 : Real) :=
        Real.exp_injective exps
      norm_num at arguments
    norm_num [NamedBlackbodyFitAt, FormulaDomainAt,
      DimensionlessFrequencyAt, wrongNamedCosmicSpectrumFormula,
      expNonzero, sinhNonzero]
  · intro formula
    have equationThree := formula.2 () trivial
    norm_num [wrongNamedCosmicSpectrumFormula] at equationThree

/--
A physical FIRAS frequency domain does not supply equations (4)-(7): this
readout retains the nonzero denominators while falsifying the optical-depth
formula for `y`.
-/
theorem named_distortion_limit_does_not_supply_equations_four_through_seven :
    NamedDistortionLimitAt wrongNamedCosmicSpectrumFormula /\
      Not wrongNamedCosmicSpectrumFormula.DistortionSourceFormulaAt := by
  constructor
  · have expPositive : 1 < Real.exp (1 : Real) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    have expNonzero : Real.exp (1 : Real) - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr expPositive)
    have sinhNonzero : Real.sinh ((1 : Real) / 2) ≠ 0 := by
      rw [Real.sinh_eq]
      intro zero
      have exps :
          Real.exp ((1 : Real) / 2) = Real.exp (-(1 / 2 : Real)) := by
        linarith
      have arguments : (1 / 2 : Real) = -(1 / 2 : Real) :=
        Real.exp_injective exps
      norm_num at arguments
    norm_num [NamedDistortionLimitAt, FormulaDomainAt,
      DimensionlessFrequencyAt, wrongNamedCosmicSpectrumFormula,
      expNonzero, sinhNonzero]
  · intro formula
    have equationSix := formula.2.2.2.1
    norm_num [EquationSixComptonParameterAt,
      wrongNamedCosmicSpectrumFormula] at equationSix

end Countermodels

end CosmicSpectrumFormulaReadout

/-- Section 2's measured band, sampling, and external-calibrator bounds. -/
structure FirasInstrumentCalibrationReadout where
  minimumWavenumberInverseCentimeters : Real
  maximumWavenumberInverseCentimeters : Real
  selectedSpectralSampleCount : Nat
  previousSpectralSampleCount : Nat
  externalCalibratorEmissivity : Real
  externalCalibratorTemperatureVariationMillikelvin : Real
  coldInstrumentReflectance : Real

namespace FirasInstrumentCalibrationReadout

def HasPrintedBandAndSampling
    (readout : FirasInstrumentCalibrationReadout) : Prop :=
  readout.minimumWavenumberInverseCentimeters = 2 ∧
    readout.maximumWavenumberInverseCentimeters = 21 ∧
      readout.selectedSpectralSampleCount = 320 ∧
        readout.previousSpectralSampleCount = 256

def HasSourceAbsoluteCalibrationScope
    (readout : FirasInstrumentCalibrationReadout) : Prop :=
  readout.HasPrintedBandAndSampling ∧
    (99997 / 100000 : Real) < readout.externalCalibratorEmissivity ∧
      readout.externalCalibratorEmissivity ≤ 1 ∧
        0 ≤ readout.externalCalibratorTemperatureVariationMillikelvin ∧
          readout.externalCalibratorTemperatureVariationMillikelvin < 1 ∧
            0 ≤ readout.coldInstrumentReflectance ∧
              readout.coldInstrumentReflectance < (3 / 100000 : Real)

noncomputable def admissibleSourceCalibration :
    FirasInstrumentCalibrationReadout where
  minimumWavenumberInverseCentimeters := 2
  maximumWavenumberInverseCentimeters := 21
  selectedSpectralSampleCount := 320
  previousSpectralSampleCount := 256
  externalCalibratorEmissivity := 99999 / 100000
  externalCalibratorTemperatureVariationMillikelvin := 1 / 2
  coldInstrumentReflectance := 2 / 100000

noncomputable def internalReferenceSubstitutedForExternalCalibration :
    FirasInstrumentCalibrationReadout :=
  { admissibleSourceCalibration with
    externalCalibratorEmissivity := 98 / 100 }

theorem source_calibration_retains_band_sampling_and_absolute_bounds :
    admissibleSourceCalibration.HasSourceAbsoluteCalibrationScope := by
  norm_num [HasSourceAbsoluteCalibrationScope, HasPrintedBandAndSampling,
    admissibleSourceCalibration]

theorem selected_band_does_not_make_internal_reference_an_absolute_calibrator :
    internalReferenceSubstitutedForExternalCalibration.HasPrintedBandAndSampling ∧
      ¬HasSourceAbsoluteCalibrationScope
        internalReferenceSubstitutedForExternalCalibration := by
  norm_num [HasSourceAbsoluteCalibrationScope, HasPrintedBandAndSampling,
    internalReferenceSubstitutedForExternalCalibration,
    admissibleSourceCalibration]

end FirasInstrumentCalibrationReadout

inductive TemperatureUncertaintyInterpretation where
  | systematicsDominatedSummary
  | statisticallyLicensedCoverage
deriving DecidableEq, Repr

/-- The three distinct Section 4 temperature methods and their shared scale. -/
structure FirasTemperatureMethodReadout where
  thermometryKelvin : Real
  thermometryUncertaintyKelvin : Real
  colorKelvin : Real
  colorUncertaintyKelvin : Real
  dipoleKelvin : Real
  dipoleUncertaintyKelvin : Real
  colorFrequencyCalibrationIdentifier : Nat
  dipoleFrequencyCalibrationIdentifier : Nat
  adoptedKelvin : Real
  adoptedUncertaintyKelvin : Real
  adoptedConfidencePercent : Real
  uncertaintyInterpretation : TemperatureUncertaintyInterpretation
  unresolvedSystematicSourceCount : Nat

namespace FirasTemperatureMethodReadout

def HasPrintedMethodValues
    (readout : FirasTemperatureMethodReadout) : Prop :=
  readout.thermometryKelvin = (2730 / 1000 : Real) ∧
    readout.thermometryUncertaintyKelvin = (1 / 1000 : Real) ∧
      readout.colorKelvin = (27255 / 10000 : Real) ∧
        readout.colorUncertaintyKelvin = (9 / 10000 : Real) ∧
          readout.dipoleKelvin = (2717 / 1000 : Real) ∧
            readout.dipoleUncertaintyKelvin = (7 / 1000 : Real)

def HasPrintedAdoptedNumbers
    (readout : FirasTemperatureMethodReadout) : Prop :=
  readout.adoptedKelvin = (2728 / 1000 : Real) ∧
    readout.adoptedUncertaintyKelvin = (4 / 1000 : Real) ∧
      readout.adoptedConfidencePercent = 95

def SharesColorAndDipoleFrequencyCalibration
    (readout : FirasTemperatureMethodReadout) : Prop :=
  readout.colorFrequencyCalibrationIdentifier =
    readout.dipoleFrequencyCalibrationIdentifier

def HasSourceSystematicsQualification
    (readout : FirasTemperatureMethodReadout) : Prop :=
  readout.uncertaintyInterpretation = .systematicsDominatedSummary ∧
    0 < readout.unresolvedSystematicSourceCount

def HasSourceTemperatureAssessment
    (readout : FirasTemperatureMethodReadout) : Prop :=
  readout.HasPrintedMethodValues ∧
    readout.HasPrintedAdoptedNumbers ∧
      readout.SharesColorAndDipoleFrequencyCalibration ∧
        readout.HasSourceSystematicsQualification

def HasIndependentStatisticalCoverage
    (readout : FirasTemperatureMethodReadout) : Prop :=
  readout.colorFrequencyCalibrationIdentifier ≠
      readout.dipoleFrequencyCalibrationIdentifier ∧
    readout.uncertaintyInterpretation = .statisticallyLicensedCoverage ∧
      readout.unresolvedSystematicSourceCount = 0

noncomputable def printedSourceTemperatureAssessment :
    FirasTemperatureMethodReadout where
  thermometryKelvin := 2730 / 1000
  thermometryUncertaintyKelvin := 1 / 1000
  colorKelvin := 27255 / 10000
  colorUncertaintyKelvin := 9 / 10000
  dipoleKelvin := 2717 / 1000
  dipoleUncertaintyKelvin := 7 / 1000
  colorFrequencyCalibrationIdentifier := 1
  dipoleFrequencyCalibrationIdentifier := 1
  adoptedKelvin := 2728 / 1000
  adoptedUncertaintyKelvin := 4 / 1000
  adoptedConfidencePercent := 95
  uncertaintyInterpretation := .systematicsDominatedSummary
  unresolvedSystematicSourceCount := 1

noncomputable def falselyIndependentTemperatureMethods :
    FirasTemperatureMethodReadout :=
  { printedSourceTemperatureAssessment with
    dipoleFrequencyCalibrationIdentifier := 2 }

noncomputable def statisticallyOverclaimedTemperatureSummary :
    FirasTemperatureMethodReadout :=
  { printedSourceTemperatureAssessment with
    uncertaintyInterpretation := .statisticallyLicensedCoverage
    unresolvedSystematicSourceCount := 0 }

theorem source_temperature_methods_are_distinct_and_share_calibration :
    printedSourceTemperatureAssessment.HasSourceTemperatureAssessment ∧
      printedSourceTemperatureAssessment.thermometryKelvin ≠
          printedSourceTemperatureAssessment.colorKelvin ∧
        printedSourceTemperatureAssessment.colorKelvin ≠
          printedSourceTemperatureAssessment.dipoleKelvin := by
  norm_num [HasSourceTemperatureAssessment, HasPrintedMethodValues,
    HasPrintedAdoptedNumbers, SharesColorAndDipoleFrequencyCalibration,
    HasSourceSystematicsQualification, printedSourceTemperatureAssessment]

theorem source_confidence_label_does_not_license_independent_statistics :
    printedSourceTemperatureAssessment.HasPrintedAdoptedNumbers ∧
      printedSourceTemperatureAssessment.SharesColorAndDipoleFrequencyCalibration ∧
        ¬printedSourceTemperatureAssessment.HasIndependentStatisticalCoverage := by
  norm_num [HasPrintedAdoptedNumbers,
    SharesColorAndDipoleFrequencyCalibration,
    HasIndependentStatisticalCoverage, printedSourceTemperatureAssessment]

theorem method_values_do_not_establish_shared_frequency_calibration :
    falselyIndependentTemperatureMethods.HasPrintedMethodValues ∧
      ¬SharesColorAndDipoleFrequencyCalibration
        falselyIndependentTemperatureMethods := by
  norm_num [HasPrintedMethodValues,
    SharesColorAndDipoleFrequencyCalibration,
    falselyIndependentTemperatureMethods,
    printedSourceTemperatureAssessment]

theorem printed_confidence_numbers_do_not_establish_systematic_qualification :
    statisticallyOverclaimedTemperatureSummary.HasPrintedAdoptedNumbers ∧
      ¬HasSourceSystematicsQualification
        statisticallyOverclaimedTemperatureSummary := by
  norm_num [HasPrintedAdoptedNumbers, HasSourceSystematicsQualification,
    statisticallyOverclaimedTemperatureSummary,
    printedSourceTemperatureAssessment]

theorem dipole_method_interval_touches_but_does_not_equal_adopted_interval :
    printedSourceTemperatureAssessment.dipoleKelvin <
        printedSourceTemperatureAssessment.adoptedKelvin -
          printedSourceTemperatureAssessment.adoptedUncertaintyKelvin ∧
      printedSourceTemperatureAssessment.dipoleKelvin +
          printedSourceTemperatureAssessment.dipoleUncertaintyKelvin =
        printedSourceTemperatureAssessment.adoptedKelvin -
          printedSourceTemperatureAssessment.adoptedUncertaintyKelvin := by
  norm_num [printedSourceTemperatureAssessment]

end FirasTemperatureMethodReadout

/-- Section 5.2 and Table 2's corrected dipole and quoted angular errors. -/
structure FirasDipoleMeasurementReadout where
  uncorrectedAmplitudeMillikelvin : Real
  beamCorrectionMillikelvin : Real
  correctedAmplitudeMillikelvin : Real
  statisticalUncertaintyMillikelvin : Real
  galacticSystematicUncertaintyMillikelvin : Real
  reportedUncertaintyMillikelvin : Real
  galacticLongitudeDegrees : Real
  galacticLatitudeDegrees : Real
  oneSigmaDirectionUncertaintyDegrees : Real
  ninetyFivePercentDirectionUncertaintyDegrees : Real
  confidencePercent : Real
  dopplerSpeedConversionKilometersPerSecondPerMillikelvin : Real
  inferredPeculiarSpeedKilometersPerSecond : Real

namespace FirasDipoleMeasurementReadout

def HasPrintedDipoleAmplitudeAndDirection
    (readout : FirasDipoleMeasurementReadout) : Prop :=
  readout.uncorrectedAmplitudeMillikelvin = (3369 / 1000 : Real) ∧
    readout.beamCorrectionMillikelvin = (3 / 1000 : Real) ∧
      readout.correctedAmplitudeMillikelvin = (3372 / 1000 : Real) ∧
        readout.statisticalUncertaintyMillikelvin = (4 / 1000 : Real) ∧
          readout.galacticSystematicUncertaintyMillikelvin =
              (6 / 1000 : Real) ∧
            readout.reportedUncertaintyMillikelvin = (7 / 1000 : Real) ∧
              readout.galacticLongitudeDegrees = (26414 / 100 : Real) ∧
                readout.galacticLatitudeDegrees = (4826 / 100 : Real) ∧
                  readout.oneSigmaDirectionUncertaintyDegrees =
                      (15 / 100 : Real) ∧
                    readout.ninetyFivePercentDirectionUncertaintyDegrees =
                        (30 / 100 : Real) ∧
                      readout.confidencePercent = 95

def HasBeamCorrectedAmplitude
    (readout : FirasDipoleMeasurementReadout) : Prop :=
  readout.correctedAmplitudeMillikelvin =
    readout.uncorrectedAmplitudeMillikelvin +
      readout.beamCorrectionMillikelvin

def HasRoundedQuadratureUncertainty
    (readout : FirasDipoleMeasurementReadout) : Prop :=
  (readout.reportedUncertaintyMillikelvin - (1 / 1000 : Real)) ^ 2 <
      readout.statisticalUncertaintyMillikelvin ^ 2 +
        readout.galacticSystematicUncertaintyMillikelvin ^ 2 ∧
    readout.statisticalUncertaintyMillikelvin ^ 2 +
        readout.galacticSystematicUncertaintyMillikelvin ^ 2 <
      (readout.reportedUncertaintyMillikelvin + (1 / 1000 : Real)) ^ 2

def HasSourceDipoleMeasurement
    (readout : FirasDipoleMeasurementReadout) : Prop :=
  readout.HasPrintedDipoleAmplitudeAndDirection ∧
    readout.HasBeamCorrectedAmplitude ∧
      readout.HasRoundedQuadratureUncertainty

def HasImportedDopplerSpeedInference
    (readout : FirasDipoleMeasurementReadout) : Prop :=
  readout.inferredPeculiarSpeedKilometersPerSecond = 371 ∧
    readout.inferredPeculiarSpeedKilometersPerSecond =
      readout.dopplerSpeedConversionKilometersPerSecondPerMillikelvin *
        readout.correctedAmplitudeMillikelvin

noncomputable def printedSourceDipoleMeasurement :
    FirasDipoleMeasurementReadout where
  uncorrectedAmplitudeMillikelvin := 3369 / 1000
  beamCorrectionMillikelvin := 3 / 1000
  correctedAmplitudeMillikelvin := 3372 / 1000
  statisticalUncertaintyMillikelvin := 4 / 1000
  galacticSystematicUncertaintyMillikelvin := 6 / 1000
  reportedUncertaintyMillikelvin := 7 / 1000
  galacticLongitudeDegrees := 26414 / 100
  galacticLatitudeDegrees := 4826 / 100
  oneSigmaDirectionUncertaintyDegrees := 15 / 100
  ninetyFivePercentDirectionUncertaintyDegrees := 30 / 100
  confidencePercent := 95
  dopplerSpeedConversionKilometersPerSecondPerMillikelvin :=
    371000 / 3372
  inferredPeculiarSpeedKilometersPerSecond := 371

noncomputable def measuredDipoleWithoutDopplerConversion :
    FirasDipoleMeasurementReadout :=
  { printedSourceDipoleMeasurement with
    dopplerSpeedConversionKilometersPerSecondPerMillikelvin := 0
    inferredPeculiarSpeedKilometersPerSecond := 0 }

theorem source_dipole_retains_beam_correction_and_rounded_systematics :
    printedSourceDipoleMeasurement.HasSourceDipoleMeasurement ∧
      printedSourceDipoleMeasurement.HasImportedDopplerSpeedInference := by
  norm_num [HasSourceDipoleMeasurement,
    HasPrintedDipoleAmplitudeAndDirection, HasBeamCorrectedAmplitude,
    HasRoundedQuadratureUncertainty, HasImportedDopplerSpeedInference,
    printedSourceDipoleMeasurement]
  rfl

theorem quoted_dipole_uncertainty_is_not_an_exact_quadrature_equality :
    printedSourceDipoleMeasurement.HasRoundedQuadratureUncertainty ∧
      printedSourceDipoleMeasurement.reportedUncertaintyMillikelvin ^ 2 ≠
        printedSourceDipoleMeasurement.statisticalUncertaintyMillikelvin ^ 2 +
          printedSourceDipoleMeasurement.galacticSystematicUncertaintyMillikelvin ^ 2 := by
  norm_num [HasRoundedQuadratureUncertainty,
    printedSourceDipoleMeasurement]

theorem measured_dipole_does_not_supply_doppler_speed_without_conversion :
    measuredDipoleWithoutDopplerConversion.HasSourceDipoleMeasurement ∧
      ¬HasImportedDopplerSpeedInference
        measuredDipoleWithoutDopplerConversion := by
  norm_num [HasSourceDipoleMeasurement,
    HasPrintedDipoleAmplitudeAndDirection, HasBeamCorrectedAmplitude,
    HasRoundedQuadratureUncertainty, HasImportedDopplerSpeedInference,
    measuredDipoleWithoutDopplerConversion,
    printedSourceDipoleMeasurement]

theorem one_sigma_dipole_direction_is_not_the_reported_confidence_interval :
    printedSourceDipoleMeasurement.oneSigmaDirectionUncertaintyDegrees ≠
      printedSourceDipoleMeasurement.ninetyFivePercentDirectionUncertaintyDegrees := by
  norm_num [printedSourceDipoleMeasurement]

end FirasDipoleMeasurementReadout

inductive DistortionFitMode where
  | chemicalPotential
  | comptonization
deriving DecidableEq, Repr

/-- Sections 6-7 assign distinct distortion fits to distinct redshift epochs. -/
structure FirasDistortionEpochReadout where
  chemicalPotentialEpochRedshift : Nat
  comptonEpochRedshift : Nat
  chemicalPotentialFitMode : DistortionFitMode
  comptonFitMode : DistortionFitMode
  chemicalPotentialValue : Real
  chemicalPotentialUpperBound : Real
  comptonParameterValue : Real
  comptonParameterUpperBound : Real
  confidencePercent : Real
  boseEinsteinEnergyReleaseFraction : Real
  comptonEnergyReleaseFraction : Real

namespace FirasDistortionEpochReadout

def HasSourceRedshiftEpochs
    (readout : FirasDistortionEpochReadout) : Prop :=
  100000 < readout.chemicalPotentialEpochRedshift ∧
    readout.chemicalPotentialEpochRedshift < 3000000 ∧
      0 < readout.comptonEpochRedshift ∧
        readout.comptonEpochRedshift < 100000

def HasSeparatelySelectedSourceFits
    (readout : FirasDistortionEpochReadout) : Prop :=
  readout.chemicalPotentialFitMode = .chemicalPotential ∧
    readout.comptonFitMode = .comptonization

def HasSourceConfidenceBounds
    (readout : FirasDistortionEpochReadout) : Prop :=
  readout.chemicalPotentialUpperBound = (9 / 100000 : Real) ∧
    readout.comptonParameterUpperBound = (15 / 1000000 : Real) ∧
      readout.confidencePercent = 95 ∧
        |readout.chemicalPotentialValue| <
            readout.chemicalPotentialUpperBound ∧
          |readout.comptonParameterValue| <
            readout.comptonParameterUpperBound

def HasSourceDistortionMeasurement
    (readout : FirasDistortionEpochReadout) : Prop :=
  readout.HasSourceRedshiftEpochs ∧
    readout.HasSeparatelySelectedSourceFits ∧
      readout.HasSourceConfidenceBounds

def HasImportedEpochDependentEnergyConversions
    (readout : FirasDistortionEpochReadout) : Prop :=
  readout.boseEinsteinEnergyReleaseFraction =
      (71 / 100 : Real) * readout.chemicalPotentialValue ∧
    readout.comptonEnergyReleaseFraction =
      4 * readout.comptonParameterValue

noncomputable def admissibleSourceDistortionEpochs :
    FirasDistortionEpochReadout where
  chemicalPotentialEpochRedshift := 1000000
  comptonEpochRedshift := 10000
  chemicalPotentialFitMode := .chemicalPotential
  comptonFitMode := .comptonization
  chemicalPotentialValue := 1 / 100000
  chemicalPotentialUpperBound := 9 / 100000
  comptonParameterValue := 1 / 1000000
  comptonParameterUpperBound := 15 / 1000000
  confidencePercent := 95
  boseEinsteinEnergyReleaseFraction := (71 / 100) * (1 / 100000)
  comptonEnergyReleaseFraction := 4 * (1 / 1000000)

noncomputable def swappedDistortionEpochs : FirasDistortionEpochReadout :=
  { admissibleSourceDistortionEpochs with
    chemicalPotentialEpochRedshift := 10000
    comptonEpochRedshift := 1000000 }

noncomputable def conflatedJointDistortionFit : FirasDistortionEpochReadout :=
  { admissibleSourceDistortionEpochs with
    comptonFitMode := .chemicalPotential }

noncomputable def distortionEpochsWithoutEnergyConversion :
    FirasDistortionEpochReadout :=
  { admissibleSourceDistortionEpochs with
    boseEinsteinEnergyReleaseFraction := 0
    comptonEnergyReleaseFraction := 0 }

theorem source_distortion_fits_have_separate_epochs_and_imported_conversions :
    admissibleSourceDistortionEpochs.HasSourceDistortionMeasurement ∧
      HasImportedEpochDependentEnergyConversions
        admissibleSourceDistortionEpochs := by
  norm_num [HasSourceDistortionMeasurement, HasSourceRedshiftEpochs,
    HasSeparatelySelectedSourceFits, HasSourceConfidenceBounds,
    HasImportedEpochDependentEnergyConversions,
    admissibleSourceDistortionEpochs]

theorem source_confidence_bounds_do_not_identify_distortion_epochs :
    swappedDistortionEpochs.HasSourceConfidenceBounds ∧
      ¬swappedDistortionEpochs.HasSourceRedshiftEpochs := by
  norm_num [HasSourceConfidenceBounds, HasSourceRedshiftEpochs,
    swappedDistortionEpochs, admissibleSourceDistortionEpochs]

theorem separate_confidence_bounds_do_not_license_a_joint_distortion_fit :
    conflatedJointDistortionFit.HasSourceConfidenceBounds ∧
      ¬conflatedJointDistortionFit.HasSeparatelySelectedSourceFits := by
  norm_num [HasSourceConfidenceBounds, HasSeparatelySelectedSourceFits,
    conflatedJointDistortionFit, admissibleSourceDistortionEpochs]
  decide

theorem source_epoch_assignment_does_not_supply_imported_energy_conversion :
    distortionEpochsWithoutEnergyConversion.HasSourceDistortionMeasurement ∧
      ¬HasImportedEpochDependentEnergyConversions
        distortionEpochsWithoutEnergyConversion := by
  norm_num [HasSourceDistortionMeasurement, HasSourceRedshiftEpochs,
    HasSeparatelySelectedSourceFits, HasSourceConfidenceBounds,
    HasImportedEpochDependentEnergyConversions,
    distortionEpochsWithoutEnergyConversion,
    admissibleSourceDistortionEpochs]

end FirasDistortionEpochReadout

structure FirasFramework (T : FixsenTypes) where
  selectedDescription : T.Description
  firasInstrument : T.Instrument
  fullLowFrequencyObservation : T.Observation
  externalBlackbodyCalibrator : T.Reference
  calibratedSkySpectra : T.RawSignal
  microwaveMonopole : T.Background
  galacticAndInstrumentComponents : T.Contaminants
  alternateAnalysisSuite : T.CheckSuite
  fullUncertainty : T.Uncertainty
  monopoleSpectrum : T.Spectrum
  planckSpectrum : T.Spectrum
  dipoleSpectrum : T.Spectrum
  selectedTemperature : T.Temperature
  selectedDipole : T.Dipole
  chemicalPotentialDistortion : T.Distortion
  comptonDistortion : T.Distortion
  allowedEnergyRelease : T.EnergyRelease
  fullMissionRegime : T.Regime
  selectedFitFrequency : T.Frequency
  instrumentCalibrationReadout : FirasInstrumentCalibrationReadout
  temperatureMethodReadout : FirasTemperatureMethodReadout
  dipoleMeasurementReadout : FirasDipoleMeasurementReadout
  distortionEpochReadout : FirasDistortionEpochReadout
  cosmicSpectrumFormulaReadout :
    CosmicSpectrumFormulaReadout T.Frequency T.Distortion
  frequencyInFitAt : T.Frequency -> T.Regime -> Prop
  spectrumIntensityValueAt : T.Spectrum -> T.Frequency -> Real
  planckIntensityValueAt : T.Temperature -> T.Frequency -> Real
  fitResidualValueAt : T.Spectrum -> T.Spectrum -> T.Frequency -> Real
  weightedResidualRmsValueAt :
    T.Spectrum -> T.Spectrum -> T.Uncertainty -> Real
  peakBrightnessValueAt : T.Spectrum -> T.Temperature -> Real
  frequencyValueReadoutRepresentsAt :
    (T.Frequency -> Real) -> T.Regime -> Prop
  planckTemperatureDerivativeReadoutRepresentsAt :
    (T.Frequency -> Real) -> T.Temperature -> Prop
  galacticTemplateReadoutRepresentsAt :
    (T.Frequency -> Real) -> T.Contaminants -> Prop
  temperatureShiftValueRepresentsAt : Real -> T.Temperature -> Prop
  galacticAmplitudeValueRepresentsAt : Real -> T.Contaminants -> Prop
  distortionParameterValueRepresentsAt : Real -> T.Distortion -> Prop
  distortionDerivativeReadoutRepresentsAt :
    (T.Frequency -> Real) -> T.Distortion -> Prop
  boseEinsteinSpectrumReadoutRepresentsAt :
    (T.Frequency -> Real) -> T.Distortion -> Prop
  chemicalPotentialDerivativeReadoutRepresentsAt :
    (T.Frequency -> Real) -> T.Distortion -> Prop
  comptonDistortionDerivativeReadoutRepresentsAt :
    (T.Frequency -> Real) -> T.Distortion -> Prop
  temperatureValueRepresentsAt : Real -> T.Temperature -> Prop
  comptonOpticalDepthInputsRepresentAt :
    ((Real -> Real) -> Real) -> (Real -> Real) -> (Real -> Real) ->
      T.Distortion -> T.Temperature -> Prop
  validity : ValidityContext T.Description T.Regime
  instrumentObservesAt : T.Instrument -> T.Observation -> T.Regime -> Prop
  calibrationReferenceUsedAt : T.Reference -> T.Instrument -> T.Regime -> Prop
  rawSignalRecordedAt : T.Observation -> T.RawSignal -> T.Regime -> Prop
  contaminantsSelectedAt :
    T.Contaminants -> T.Observation -> T.Regime -> Prop
  checkSuiteSelectedAt : T.CheckSuite -> T.Observation -> T.Regime -> Prop
  calibrationCalculatedAt :
    T.Instrument -> T.Reference -> T.RawSignal -> T.Uncertainty ->
      T.Regime -> Prop
  backgroundSeparatedAt :
    T.RawSignal -> T.Contaminants -> T.Background -> T.Regime -> Prop
  uncertaintyAssignedAt : T.Background -> T.Uncertainty -> T.Regime -> Prop
  checksAppliedAt :
    T.CheckSuite -> T.Instrument -> T.Observation -> T.Regime -> Prop
  residualStableAcrossChecksAt :
    T.Background -> T.CheckSuite -> T.Uncertainty -> T.Regime -> Prop
  selectedContaminantsInsufficientAt :
    T.Contaminants -> T.Background -> T.Uncertainty -> T.Regime -> Prop
  detectionInterpretationAdmissibleAt :
    T.Background -> T.Observation -> T.Regime -> Prop
  backgroundDetectedAt : T.Background -> T.Regime -> Prop
  /-- Exact physical temperature is independent of the three estimates and
  their systematics-dominated adopted summary in Section 4. -/
  physicallyHasTemperatureAt : T.Background -> T.Temperature -> T.Regime -> Prop
  differentialInterferometerComparesSkyAndInternalReferenceAt :
    T.Instrument -> T.Observation -> T.Regime -> Prop
  externalCalibratorFillsApertureAndIsNearlyBlackAt :
    T.Reference -> T.Instrument -> T.Regime -> Prop
  nearNullOperationReducesGainDriftSensitivityAt :
    T.Instrument -> T.Regime -> Prop
  fullLowFrequencyMissionDataSelectedAt :
    T.Observation -> T.Regime -> Prop
  sortingAndDeglitchingCalculatedAt :
    T.RawSignal -> T.Uncertainty -> T.Regime -> Prop
  varianceAndCovarianceCalculatedAt :
    T.RawSignal -> T.Uncertainty -> T.Regime -> Prop
  absoluteCalibrationCalculatedAt :
    T.Instrument -> T.Reference -> T.RawSignal -> T.Uncertainty ->
      T.Regime -> Prop
  barycenterCorrectionCalculatedAt : T.RawSignal -> T.Regime -> Prop
  destripingAndPixelSpectraCalculatedAt : T.RawSignal -> T.Regime -> Prop
  spatialTemplateSeparationCalculatedAt :
    T.RawSignal -> T.Contaminants -> T.Background -> T.Spectrum ->
      T.Regime -> Prop
  alternateGalacticModelsCutsAndSubsetsCheckedAt :
    T.CheckSuite -> T.RawSignal -> T.Regime -> Prop
  systematicCloudDefinesUncertaintyAt :
    T.CheckSuite -> T.Background -> T.Uncertainty -> T.Regime -> Prop
  thermometryTemperatureCalculatedAt :
    T.Reference -> T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  colorTemperatureCalculatedAt :
    T.Spectrum -> T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  dipoleTemperatureCalculatedAt :
    T.Spectrum -> T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  temperatureMethodsConsistentWithinSystematicsAt :
    T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  temperatureUncertaintyDominatedBySystematicsAt :
    T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  reportedTemperatureUncertaintyNotTrueStatisticalAt :
    T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  additionalTemperatureSystematicsRemainAt :
    T.Temperature -> T.Uncertainty -> T.Regime -> Prop
  dipolePlanckDerivativeFitCalculatedAt :
    T.Spectrum -> T.Dipole -> T.Temperature -> T.Regime -> Prop
  dipoleDirectionAndAmplitudeCalculatedAt :
    T.Dipole -> T.Uncertainty -> T.Regime -> Prop
  dipoleAgreesWithIndependentDmrAt :
    T.Dipole -> T.Uncertainty -> T.Regime -> Prop
  dopplerInterpretationConsistentAt : T.Dipole -> T.Regime -> Prop
  chemicalPotentialLimitCalculatedAt :
    T.Spectrum -> T.Distortion -> T.Uncertainty -> T.Regime -> Prop
  comptonizationLimitCalculatedAt :
    T.Spectrum -> T.Distortion -> T.Uncertainty -> T.Regime -> Prop
  residualGalacticContaminationRetainedAt :
    T.Spectrum -> T.Uncertainty -> T.Regime -> Prop
  wrightEnergyReleaseInterpretationImportedAt :
    T.Distortion -> T.Distortion -> T.EnergyRelease -> T.Regime -> Prop
  energyReleaseBoundInterpretedAt :
    T.EnergyRelease -> T.Regime -> Prop
  externalCalibratorFullAccountDeferredAt :
    T.Reference -> T.Regime -> Prop
  theoryUsesBackgroundModel :
    FixsenTheory ->
      CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
        Prop
  backgroundModelRepresentsWorld :
    CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
      FixsenWorld -> Prop
  theoryClaim :
    FixsenTheory ->
      CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
        CalibratedResidualBackgroundClaim -> Prop
  physicalClaim :
    FixsenWorld ->
      CalibratedResidualBackgroundModel
        T.Description T.Instrument T.Observation T.Reference T.RawSignal
          T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime ->
        CalibratedResidualBackgroundClaim -> Prop

namespace FirasFramework

variable {T : FixsenTypes}

/--
The scalar Section 6 readout belongs to the same selected fitted-frequency
domain, monopole spectrum, Planck spectrum, temperature, Galactic component,
and chemical-potential or Compton distortion objects used by the FIRAS
routes. Without these bridges, a free real identity cannot count as Fixsen
et al.'s equations (3)-(7).
-/
def CosmicSpectrumFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : FirasFramework T) : Prop :=
  let readout := framework.cosmicSpectrumFormulaReadout
  readout.selectedFitFrequency = framework.selectedFitFrequency /\
    readout.frequencyInFitAt =
        (fun frequency =>
          framework.frequencyInFitAt frequency framework.fullMissionRegime) /\
      readout.monopoleIntensityValueAt =
          framework.spectrumIntensityValueAt framework.monopoleSpectrum /\
        readout.planckIntensityValueAt =
            framework.planckIntensityValueAt framework.selectedTemperature /\
          (readout.selectedGenericDistortion =
              framework.chemicalPotentialDistortion ∨
            readout.selectedGenericDistortion =
              framework.comptonDistortion) /\
            framework.frequencyValueReadoutRepresentsAt
                readout.frequencyValueAt framework.fullMissionRegime /\
              framework.planckTemperatureDerivativeReadoutRepresentsAt
                  readout.planckTemperatureDerivativeValueAt
                  framework.selectedTemperature /\
                framework.galacticTemplateReadoutRepresentsAt
                    readout.galacticTemplateValueAt
                    framework.galacticAndInstrumentComponents /\
                  framework.temperatureShiftValueRepresentsAt
                      readout.temperatureShiftValue
                      framework.selectedTemperature /\
                    framework.galacticAmplitudeValueRepresentsAt
                        readout.galacticAmplitudeValue
                        framework.galacticAndInstrumentComponents /\
                      framework.distortionParameterValueRepresentsAt
                          readout.genericDistortionParameterValue
                          readout.selectedGenericDistortion /\
                        framework.distortionDerivativeReadoutRepresentsAt
                            readout.genericDistortionDerivativeValueAt
                            readout.selectedGenericDistortion /\
                          framework.boseEinsteinSpectrumReadoutRepresentsAt
                              readout.boseEinsteinSpectrumValueAt
                              framework.chemicalPotentialDistortion /\
                            framework.chemicalPotentialDerivativeReadoutRepresentsAt
                                readout.chemicalPotentialDerivativeValueAt
                                framework.chemicalPotentialDistortion /\
                              framework.distortionParameterValueRepresentsAt
                                  readout.chemicalPotentialValue
                                  framework.chemicalPotentialDistortion /\
                                framework.distortionParameterValueRepresentsAt
                                    readout.comptonParameterValue
                                    framework.comptonDistortion /\
                                  framework.comptonDistortionDerivativeReadoutRepresentsAt
                                      readout.comptonDistortionDerivativeValueAt
                                      framework.comptonDistortion /\
                                    framework.temperatureValueRepresentsAt
                                        readout.referenceTemperatureValue
                                        framework.selectedTemperature /\
                                      framework.comptonOpticalDepthInputsRepresentAt
                                          readout.opticalDepthIntegral
                                          readout.electronTemperatureValueAtOpticalDepth
                                          readout.photonTemperatureValueAtOpticalDepth
                                          framework.comptonDistortion
                                          framework.selectedTemperature

def SelectedLinearFitFormulaAt
    (framework : FirasFramework T) : Prop :=
  framework.CosmicSpectrumFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.cosmicSpectrumFormulaReadout.LinearFitSourceFormulaAt

def SelectedDistortionFormulaAt
    (framework : FirasFramework T) : Prop :=
  framework.CosmicSpectrumFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.cosmicSpectrumFormulaReadout.DistortionSourceFormulaAt

/--
Section 6's frequency-by-frequency monopole fit. The measured monopole is a
Planck spectrum plus a retained residual; it is not asserted to equal an
exact blackbody at every frequency.
-/
def MonopolePlanckResidualEquationAt
    (framework : FirasFramework T) (spectrum planck : T.Spectrum)
    (temperature : T.Temperature) (regime : T.Regime) : Prop :=
  spectrum = framework.monopoleSpectrum ∧
    planck = framework.planckSpectrum ∧
      temperature = framework.selectedTemperature ∧
        regime = framework.fullMissionRegime ∧
          framework.frequencyInFitAt framework.selectedFitFrequency regime ∧
            ∀ frequency,
              framework.frequencyInFitAt frequency regime →
                framework.spectrumIntensityValueAt spectrum frequency =
                    framework.planckIntensityValueAt temperature frequency +
                      framework.fitResidualValueAt spectrum planck frequency ∧
                  framework.spectrumIntensityValueAt planck frequency =
                    framework.planckIntensityValueAt temperature frequency

/--
The former blackbody-fit label now exposes the retained residual equation.
The Planck-law evaluation itself remains an explicit imported calculation
rather than a locally proved analytic formula.
-/
def monopoleFitsPlanckSpectrumAt
    (framework : FirasFramework T) (spectrum planck : T.Spectrum)
    (temperature : T.Temperature) (regime : T.Regime) : Prop :=
  framework.MonopolePlanckResidualEquationAt spectrum planck temperature regime

/--
The abstract and summary report a weighted RMS residual below 50 parts per
million of the peak brightness.  Positivity and nonnegativity keep the ratio
from becoming a vacuous signed bound.
-/
def weightedResidualWithinBoundAt
    (framework : FirasFramework T) (spectrum planck : T.Spectrum)
    (uncertainty : T.Uncertainty) (regime : T.Regime) : Prop :=
  spectrum = framework.monopoleSpectrum ∧
    planck = framework.planckSpectrum ∧
      uncertainty = framework.fullUncertainty ∧
        regime = framework.fullMissionRegime ∧
          0 < framework.peakBrightnessValueAt planck
              framework.selectedTemperature ∧
            0 ≤ framework.weightedResidualRmsValueAt spectrum planck
                uncertainty ∧
              framework.weightedResidualRmsValueAt spectrum planck
                  uncertainty /
                    framework.peakBrightnessValueAt planck
                      framework.selectedTemperature <
                (50 : Real) / 1000000

def toCalibratedResidualBackgroundContext
    (framework : FirasFramework T) :
    CalibratedResidualBackgroundContext
      T.Description T.Instrument T.Observation T.Reference T.RawSignal
        T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime where
  selectedDescription := framework.selectedDescription
  selectedInstrument := framework.firasInstrument
  selectedObservation := framework.fullLowFrequencyObservation
  selectedCalibrationReference := framework.externalBlackbodyCalibrator
  selectedRawSignal := framework.calibratedSkySpectra
  selectedBackgroundSignal := framework.microwaveMonopole
  selectedContaminants := framework.galacticAndInstrumentComponents
  selectedCheckSuite := framework.alternateAnalysisSuite
  selectedUncertainty := framework.fullUncertainty
  selectedRegime := framework.fullMissionRegime
  validity := framework.validity
  instrumentObservesAt := framework.instrumentObservesAt
  calibrationReferenceUsedAt := framework.calibrationReferenceUsedAt
  rawSignalRecordedAt := framework.rawSignalRecordedAt
  contaminantsSelectedAt := framework.contaminantsSelectedAt
  checkSuiteSelectedAt := framework.checkSuiteSelectedAt
  calibrationCalculatedAt := framework.calibrationCalculatedAt
  backgroundSeparatedAt := framework.backgroundSeparatedAt
  uncertaintyAssignedAt := framework.uncertaintyAssignedAt
  checksAppliedAt := framework.checksAppliedAt
  residualStableAcrossChecksAt := framework.residualStableAcrossChecksAt
  selectedContaminantsInsufficientAt :=
    framework.selectedContaminantsInsufficientAt
  detectionInterpretationAdmissibleAt :=
    framework.detectionInterpretationAdmissibleAt
  backgroundDetectedAt := framework.backgroundDetectedAt

def sharedBackgroundModel
    (framework : FirasFramework T) :
    CalibratedResidualBackgroundModel
      T.Description T.Instrument T.Observation T.Reference T.RawSignal
        T.Background T.Contaminants T.CheckSuite T.Uncertainty T.Regime :=
  framework.toCalibratedResidualBackgroundContext.selectedModel

theorem background_model_retains_paper_semantics
    (framework : FirasFramework T) :
    framework.toCalibratedResidualBackgroundContext
      |>.SelectedCalibratedResidualBackgroundSemanticsAt
        framework.sharedBackgroundModel :=
  rfl

def FirasObservationSetup (framework : FirasFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.fullMissionRegime ∧
    framework.instrumentObservesAt
        framework.firasInstrument framework.fullLowFrequencyObservation
          framework.fullMissionRegime ∧
      framework.differentialInterferometerComparesSkyAndInternalReferenceAt
          framework.firasInstrument framework.fullLowFrequencyObservation
            framework.fullMissionRegime ∧
        framework.calibrationReferenceUsedAt
            framework.externalBlackbodyCalibrator framework.firasInstrument
              framework.fullMissionRegime ∧
          framework.externalCalibratorFillsApertureAndIsNearlyBlackAt
              framework.externalBlackbodyCalibrator framework.firasInstrument
                framework.fullMissionRegime ∧
            framework.nearNullOperationReducesGainDriftSensitivityAt
                framework.firasInstrument framework.fullMissionRegime ∧
              framework.fullLowFrequencyMissionDataSelectedAt
                  framework.fullLowFrequencyObservation
                    framework.fullMissionRegime ∧
                framework.rawSignalRecordedAt
                    framework.fullLowFrequencyObservation
                      framework.calibratedSkySpectra
                        framework.fullMissionRegime ∧
                  framework.contaminantsSelectedAt
                      framework.galacticAndInstrumentComponents
                        framework.fullLowFrequencyObservation
                          framework.fullMissionRegime ∧
                    framework.checkSuiteSelectedAt
                      framework.alternateAnalysisSuite
                        framework.fullLowFrequencyObservation
                          framework.fullMissionRegime ∧
                      FirasInstrumentCalibrationReadout.HasSourceAbsoluteCalibrationScope
                        framework.instrumentCalibrationReadout

theorem observation_setup_retains_printed_absolute_calibration_bounds
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup) :
    framework.instrumentCalibrationReadout.HasSourceAbsoluteCalibrationScope := by
  rcases setup with
    ⟨_valid, _observes, _differential, _reference, _black, _null, _full,
      _raw, _contaminants, _checks, sourceCalibration⟩
  exact sourceCalibration

theorem firas_setup_realizes_shared_setup
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup) :
    framework.sharedBackgroundModel.SelectedSetup := by
  rcases setup with
    ⟨valid, observes, _differential, reference, _black, _null, _full,
      raw, contaminants, checks, _sourceCalibration⟩
  exact ⟨valid, observes, reference, raw, contaminants, checks⟩

theorem firas_setup_realizes_shared_selected_setup
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup) :
    framework.toCalibratedResidualBackgroundContext
      |>.SelectedCalibratedResidualBackgroundSetupAt
        framework.sharedBackgroundModel :=
  ⟨framework.background_model_retains_paper_semantics,
    framework.firas_setup_realizes_shared_setup setup⟩

def FullDataReductionCalculation (framework : FirasFramework T) : Prop :=
  framework.FirasObservationSetup ->
    framework.sortingAndDeglitchingCalculatedAt
        framework.calibratedSkySpectra framework.fullUncertainty
          framework.fullMissionRegime ∧
      framework.varianceAndCovarianceCalculatedAt
          framework.calibratedSkySpectra framework.fullUncertainty
            framework.fullMissionRegime ∧
        framework.absoluteCalibrationCalculatedAt
            framework.firasInstrument framework.externalBlackbodyCalibrator
              framework.calibratedSkySpectra framework.fullUncertainty
                framework.fullMissionRegime ∧
          framework.barycenterCorrectionCalculatedAt
              framework.calibratedSkySpectra framework.fullMissionRegime ∧
            framework.destripingAndPixelSpectraCalculatedAt
                framework.calibratedSkySpectra framework.fullMissionRegime ∧
              framework.calibrationCalculatedAt
                framework.firasInstrument framework.externalBlackbodyCalibrator
                  framework.calibratedSkySpectra framework.fullUncertainty
                    framework.fullMissionRegime

def EstablishedFullDataReduction (framework : FirasFramework T) : Prop :=
  framework.FirasObservationSetup ∧
    framework.FullDataReductionCalculation ∧
      framework.sortingAndDeglitchingCalculatedAt
          framework.calibratedSkySpectra framework.fullUncertainty
            framework.fullMissionRegime ∧
        framework.varianceAndCovarianceCalculatedAt
            framework.calibratedSkySpectra framework.fullUncertainty
              framework.fullMissionRegime ∧
          framework.absoluteCalibrationCalculatedAt
              framework.firasInstrument framework.externalBlackbodyCalibrator
                framework.calibratedSkySpectra framework.fullUncertainty
                  framework.fullMissionRegime ∧
            framework.barycenterCorrectionCalculatedAt
                framework.calibratedSkySpectra framework.fullMissionRegime ∧
              framework.destripingAndPixelSpectraCalculatedAt
                framework.calibratedSkySpectra framework.fullMissionRegime

def MonopoleComponentSeparationCalculation
    (framework : FirasFramework T) : Prop :=
  framework.FirasObservationSetup ->
    framework.calibrationCalculatedAt
        framework.firasInstrument framework.externalBlackbodyCalibrator
          framework.calibratedSkySpectra framework.fullUncertainty
            framework.fullMissionRegime ->
      framework.spatialTemplateSeparationCalculatedAt
          framework.calibratedSkySpectra
            framework.galacticAndInstrumentComponents
              framework.microwaveMonopole framework.monopoleSpectrum
                framework.fullMissionRegime ∧
        framework.backgroundSeparatedAt
          framework.calibratedSkySpectra
            framework.galacticAndInstrumentComponents
              framework.microwaveMonopole framework.fullMissionRegime

def MonopoleUncertaintyCalculation (framework : FirasFramework T) : Prop :=
  framework.FirasObservationSetup ->
    framework.backgroundSeparatedAt
        framework.calibratedSkySpectra
          framework.galacticAndInstrumentComponents
            framework.microwaveMonopole framework.fullMissionRegime ->
      framework.uncertaintyAssignedAt
        framework.microwaveMonopole framework.fullUncertainty
          framework.fullMissionRegime

def AlternateAnalysisRobustnessCalculation
    (framework : FirasFramework T) : Prop :=
  framework.FirasObservationSetup ->
    framework.backgroundSeparatedAt
        framework.calibratedSkySpectra
          framework.galacticAndInstrumentComponents
            framework.microwaveMonopole framework.fullMissionRegime ->
      framework.uncertaintyAssignedAt
          framework.microwaveMonopole framework.fullUncertainty
            framework.fullMissionRegime ->
        framework.alternateGalacticModelsCutsAndSubsetsCheckedAt
            framework.alternateAnalysisSuite framework.calibratedSkySpectra
              framework.fullMissionRegime ∧
          framework.systematicCloudDefinesUncertaintyAt
              framework.alternateAnalysisSuite framework.microwaveMonopole
                framework.fullUncertainty framework.fullMissionRegime ∧
            framework.checksAppliedAt
                framework.alternateAnalysisSuite framework.firasInstrument
                  framework.fullLowFrequencyObservation
                    framework.fullMissionRegime ∧
              framework.residualStableAcrossChecksAt
                  framework.microwaveMonopole
                    framework.alternateAnalysisSuite framework.fullUncertainty
                      framework.fullMissionRegime ∧
                framework.selectedContaminantsInsufficientAt
                  framework.galacticAndInstrumentComponents
                    framework.microwaveMonopole framework.fullUncertainty
                      framework.fullMissionRegime

def MonopoleDetectionInterpretationCalculation
    (framework : FirasFramework T) : Prop :=
  framework.backgroundSeparatedAt
      framework.calibratedSkySpectra
        framework.galacticAndInstrumentComponents
          framework.microwaveMonopole framework.fullMissionRegime ->
    framework.uncertaintyAssignedAt
        framework.microwaveMonopole framework.fullUncertainty
          framework.fullMissionRegime ->
      framework.residualStableAcrossChecksAt
          framework.microwaveMonopole framework.alternateAnalysisSuite
            framework.fullUncertainty framework.fullMissionRegime ->
        framework.selectedContaminantsInsufficientAt
            framework.galacticAndInstrumentComponents
              framework.microwaveMonopole framework.fullUncertainty
                framework.fullMissionRegime ->
          framework.detectionInterpretationAdmissibleAt
            framework.microwaveMonopole
              framework.fullLowFrequencyObservation framework.fullMissionRegime

def MonopoleDetectionBridgeCalculation
    (framework : FirasFramework T) : Prop :=
  framework.detectionInterpretationAdmissibleAt
      framework.microwaveMonopole framework.fullLowFrequencyObservation
        framework.fullMissionRegime ->
    framework.backgroundDetectedAt
      framework.microwaveMonopole framework.fullMissionRegime

/-- Typed identity of the full-mission differential FIRAS derivation. -/
inductive FixsenResidualDetectionDerivation where
  | differentialInterferometryFullMissionTemplateSeparation
deriving DecidableEq, Repr

/-!
Sections 1-5: the source relation retains differential-interferometer setup,
full-mission reduction, spatial-template separation, uncertainty assignment,
alternate-analysis systematics, and the interpretation and detection bridges.
It stores no established shared endpoint or structural explanation.
-/
def fixsenResidualDetectionDerivationObtains
    (framework : FirasFramework T) :
    FixsenResidualDetectionDerivation -> Prop
  | .differentialInterferometryFullMissionTemplateSeparation =>
      framework.FirasObservationSetup ∧
        framework.FullDataReductionCalculation ∧
          framework.MonopoleComponentSeparationCalculation ∧
            framework.MonopoleUncertaintyCalculation ∧
              framework.AlternateAnalysisRobustnessCalculation ∧
                framework.MonopoleDetectionInterpretationCalculation ∧
                  framework.MonopoleDetectionBridgeCalculation

theorem paper_inputs_make_shared_detection_route_applicable
    (framework : FirasFramework T)
    (reduction : framework.EstablishedFullDataReduction)
    (separation : framework.MonopoleComponentSeparationCalculation)
    (uncertainty : framework.MonopoleUncertaintyCalculation)
    (robustness : framework.AlternateAnalysisRobustnessCalculation)
    (interpretation : framework.MonopoleDetectionInterpretationCalculation)
    (bridge : framework.MonopoleDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext.RouteApplicableAt
      framework.sharedBackgroundModel := by
  have selectedSetup :=
    framework.firas_setup_realizes_shared_selected_setup reduction.1
  have replaySetup :
      framework.sharedBackgroundModel.SelectedSetup →
        framework.FirasObservationSetup := by
    intro sharedSetup
    rcases sharedSetup with
      ⟨valid, observes, reference, raw, contaminants, checks⟩
    rcases reduction.1 with
      ⟨_cachedValid, _cachedObserves, differential, _cachedReference,
        blackCalibrator, nullOperation, fullMission, _cachedRaw,
        _cachedContaminants, _cachedChecks, sourceCalibration⟩
    exact
      ⟨valid, observes, differential, reference, blackCalibrator,
        nullOperation, fullMission, raw, contaminants, checks,
        sourceCalibration⟩
  apply
    framework.toCalibratedResidualBackgroundContext.inputs_make_route_applicable
      selectedSetup.1 selectedSetup.2
  · intro sharedSetup
    have localSetup := replaySetup sharedSetup
    exact (reduction.2.1 localSetup).2.2.2.2.2
  · intro sharedSetup calibrated
    have localSetup := replaySetup sharedSetup
    exact (separation localSetup calibrated).2
  · intro sharedSetup separated
    have localSetup := replaySetup sharedSetup
    exact uncertainty localSetup separated
  · intro sharedSetup separated assigned
    have localSetup := replaySetup sharedSetup
    rcases robustness localSetup separated assigned with
      ⟨_alternates, _cloud, checks, stable, insufficient⟩
    exact ⟨checks, stable, insufficient⟩
  · exact interpretation
  · exact bridge

theorem
    full_firas_analysis_realizes_structural_monopole_detection_explanation
    (framework : FirasFramework T)
    (reduction : framework.EstablishedFullDataReduction)
    (separation : framework.MonopoleComponentSeparationCalculation)
    (uncertainty : framework.MonopoleUncertaintyCalculation)
    (robustness : framework.AlternateAnalysisRobustnessCalculation)
    (interpretation : framework.MonopoleDetectionInterpretationCalculation)
    (bridge : framework.MonopoleDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext
      |>.DirectStructuralCalibratedResidualBackgroundExplanationAt
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.applicable_route_realizes_structural_calibrated_residual_background_explanation
      (framework.paper_inputs_make_shared_detection_route_applicable
        reduction separation uncertainty robustness interpretation bridge)

theorem
    full_firas_inputs_realize_source_structural_monopole_detection_explanation
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup)
    (reduction : framework.FullDataReductionCalculation)
    (separation : framework.MonopoleComponentSeparationCalculation)
    (uncertainty : framework.MonopoleUncertaintyCalculation)
    (robustness : framework.AlternateAnalysisRobustnessCalculation)
    (interpretation : framework.MonopoleDetectionInterpretationCalculation)
    (bridge : framework.MonopoleDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext
      |>.DirectSourceStructuralCalibratedResidualBackgroundExplanationAt
        framework.sharedBackgroundModel
          .differentialInterferometryFullMissionTemplateSeparation
            framework.fixsenResidualDetectionDerivationObtains := by
  have reductionOutputs := reduction setup
  have establishedReduction : framework.EstablishedFullDataReduction :=
    ⟨setup, reduction, reductionOutputs.1, reductionOutputs.2.1,
      reductionOutputs.2.2.1, reductionOutputs.2.2.2.1,
      reductionOutputs.2.2.2.2.1⟩
  exact
    framework.toCalibratedResidualBackgroundContext
      |>.source_derivation_and_applicable_route_realize_source_structural_calibrated_residual_background_explanation
        .differentialInterferometryFullMissionTemplateSeparation
          framework.fixsenResidualDetectionDerivationObtains
            ⟨setup, reduction, separation, uncertainty, robustness,
              interpretation, bridge⟩
            (framework.paper_inputs_make_shared_detection_route_applicable
              establishedReduction separation uncertainty robustness
                interpretation bridge)

theorem full_firas_analysis_establishes_microwave_background_detection
    (framework : FirasFramework T)
    (reduction : framework.EstablishedFullDataReduction)
    (separation : framework.MonopoleComponentSeparationCalculation)
    (uncertainty : framework.MonopoleUncertaintyCalculation)
    (robustness : framework.AlternateAnalysisRobustnessCalculation)
    (interpretation : framework.MonopoleDetectionInterpretationCalculation)
    (bridge : framework.MonopoleDetectionBridgeCalculation) :
    framework.toCalibratedResidualBackgroundContext
      |>.EstablishedCalibratedResidualBackgroundDetectionAt
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.applicable_route_establishes_background_detection
      (framework.paper_inputs_make_shared_detection_route_applicable
        reduction separation uncertainty robustness interpretation bridge)

theorem
    full_firas_analysis_exhibits_nonvacuous_shared_background_detection
    (framework : FirasFramework T)
    (reduction : framework.EstablishedFullDataReduction)
    (separation : framework.MonopoleComponentSeparationCalculation)
    (uncertainty : framework.MonopoleUncertaintyCalculation)
    (robustness : framework.AlternateAnalysisRobustnessCalculation)
    (interpretation : framework.MonopoleDetectionInterpretationCalculation)
    (bridge : framework.MonopoleDetectionBridgeCalculation) :
    framework.sharedBackgroundModel
      |>.NonvacuousCalibratedResidualBackgroundDetectionAt :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_detection_exhibits_nonvacuous_calibrated_residual_background_detection
      (framework.full_firas_analysis_establishes_microwave_background_detection
        reduction separation uncertainty robustness interpretation bridge)

/-- FIRAS detection retains the actually selected external-reference calibration. -/
theorem firas_measurement_realizes_selected_reference_calibration
    (framework : FirasFramework T)
    (reduction : framework.EstablishedFullDataReduction)
    (separation : framework.MonopoleComponentSeparationCalculation)
    (uncertainty : framework.MonopoleUncertaintyCalculation)
    (robustness : framework.AlternateAnalysisRobustnessCalculation)
    (interpretation : framework.MonopoleDetectionInterpretationCalculation)
    (bridge : framework.MonopoleDetectionBridgeCalculation) :
    framework.sharedBackgroundModel.toReferenceCalibrationContext.CalibratedBy
      framework.sharedBackgroundModel.observation
        framework.sharedBackgroundModel.calibrationReference
          framework.sharedBackgroundModel.calibrationReference
            framework.sharedBackgroundModel.rawSignal
              framework.sharedBackgroundModel.instrument
                framework.sharedBackgroundModel.regime :=
  framework.sharedBackgroundModel
    |>.nonvacuous_detection_realizes_selected_reference_calibration
      (framework
        |>.full_firas_analysis_exhibits_nonvacuous_shared_background_detection
          reduction separation uncertainty robustness interpretation bridge)

theorem calibrated_monopole_realizes_controlled_experimental_detection
    (framework : FirasFramework T)
    (established :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel) :
    framework.sharedBackgroundModel.toExperimentalInferenceContext
      |>.EstablishedControlledDetectionAt
        framework.sharedBackgroundModel.selectedExperimentalAlternative
          framework.sharedBackgroundModel.selectedExperimentalRun
            framework.sharedBackgroundModel.calibrationReference
              framework.sharedBackgroundModel.rawSignal
                framework.sharedBackgroundModel.backgroundSignal
                  framework.sharedBackgroundModel.backgroundSignal
                    framework.sharedBackgroundModel.regime :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_background_detection_realizes_controlled_experimental_detection
      framework.sharedBackgroundModel established

theorem established_monopole_realizes_every_shared_claim
    (framework : FirasFramework T)
    (established :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel) :
    ∀ claim,
      framework.toCalibratedResidualBackgroundContext.ClaimHoldsAt
        framework.sharedBackgroundModel claim :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_detection_realizes_every_shared_claim established

def toCalibratedResidualBackgroundInterpretation
    (framework : FirasFramework T) :
    CalibratedResidualBackgroundInterpretation
      FixsenTheory FixsenWorld T.Description T.Instrument T.Observation
        T.Reference T.RawSignal T.Background T.Contaminants T.CheckSuite
          T.Uncertainty T.Regime where
  theoryUsesCalibratedResidualBackgroundModel :=
    framework.theoryUsesBackgroundModel
  calibratedResidualBackgroundModelRepresentsWorld :=
    framework.backgroundModelRepresentsWorld
  theoryClaim := framework.theoryClaim
  physicalClaim := framework.physicalClaim

theorem background_model_inputs_establish_theory_model_grounding
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup)
    (theoryUse : framework.theoryUsesBackgroundModel
      .calibratedDifferentialSpectrophotometry framework.sharedBackgroundModel)
    (worldRepresentation : framework.backgroundModelRepresentsWorld
      framework.sharedBackgroundModel .fullMissionMicrowaveSky)
    (theoryTransfer :
      ∀ claim,
        framework.toCalibratedResidualBackgroundContext.ClaimHoldsAt
            framework.sharedBackgroundModel claim ->
          framework.theoryClaim .calibratedDifferentialSpectrophotometry
            framework.sharedBackgroundModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toCalibratedResidualBackgroundContext.ClaimHoldsAt
            framework.sharedBackgroundModel claim ->
          framework.physicalClaim .fullMissionMicrowaveSky
            framework.sharedBackgroundModel claim) :
    framework.toCalibratedResidualBackgroundContext
      |>.TheoryModelGroundingAt
        framework.toCalibratedResidualBackgroundInterpretation
        .calibratedDifferentialSpectrophotometry .fullMissionMicrowaveSky
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.theory_model_inputs_establish_grounding
      framework.toCalibratedResidualBackgroundInterpretation
      (framework.firas_setup_realizes_shared_selected_setup setup)
      theoryUse worldRepresentation theoryTransfer worldTransfer

theorem paper_routes_establish_grounded_monopole_detection
    (framework : FirasFramework T)
    (established :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel)
    (grounding :
      framework.toCalibratedResidualBackgroundContext
        |>.TheoryModelGroundingAt
          framework.toCalibratedResidualBackgroundInterpretation
          .calibratedDifferentialSpectrophotometry .fullMissionMicrowaveSky
          framework.sharedBackgroundModel) :
    framework.toCalibratedResidualBackgroundContext
      |>.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
        framework.toCalibratedResidualBackgroundInterpretation
        .calibratedDifferentialSpectrophotometry .fullMissionMicrowaveSky
        framework.sharedBackgroundModel :=
  framework.toCalibratedResidualBackgroundContext
    |>.established_and_grounding_establish_grounded_detection
      framework.toCalibratedResidualBackgroundInterpretation
      established grounding

theorem grounded_monopole_detection_transfers_every_shared_claim
    (framework : FirasFramework T)
    (grounded :
      framework.toCalibratedResidualBackgroundContext
        |>.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
          framework.toCalibratedResidualBackgroundInterpretation
          .calibratedDifferentialSpectrophotometry .fullMissionMicrowaveSky
          framework.sharedBackgroundModel) :
    ∀ claim,
      (framework.toCalibratedResidualBackgroundContext
        |>.toTheoryModelContext
          framework.toCalibratedResidualBackgroundInterpretation
        |>.theoryEntails
          (CalibratedResidualBackgroundContext.calibratedResidualBackgroundTheoryAt
            FixsenTheory.calibratedDifferentialSpectrophotometry
            framework.sharedBackgroundModel) claim ()) ∧
      (framework.toCalibratedResidualBackgroundContext
        |>.toTheoryModelContext
          framework.toCalibratedResidualBackgroundInterpretation
        |>.trueIn
          (CalibratedResidualBackgroundContext.calibratedResidualBackgroundWorldAt
            FixsenWorld.fullMissionMicrowaveSky
            framework.sharedBackgroundModel) claim ()) :=
  framework.toCalibratedResidualBackgroundContext
    |>.grounded_detection_transfers_all_claims_to_theory_and_world
      framework.toCalibratedResidualBackgroundInterpretation grounded

theorem full_mission_inputs_establish_data_reduction
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup)
    (calculation : framework.FullDataReductionCalculation) :
    framework.EstablishedFullDataReduction := by
  rcases calculation setup with
    ⟨deglitch, covariance, calibration, barycenter, destriping, _shared⟩
  exact
    ⟨setup, calculation, deglitch, covariance, calibration, barycenter,
      destriping⟩

def BlackbodySpectrumCalculation (framework : FirasFramework T) : Prop :=
  framework.backgroundDetectedAt
      framework.microwaveMonopole framework.fullMissionRegime ->
    framework.monopoleFitsPlanckSpectrumAt
        framework.monopoleSpectrum framework.planckSpectrum
          framework.selectedTemperature framework.fullMissionRegime ∧
      framework.weightedResidualWithinBoundAt
        framework.monopoleSpectrum framework.planckSpectrum
          framework.fullUncertainty framework.fullMissionRegime ∧
        framework.SelectedLinearFitFormulaAt

def EstablishedBlackbodySpectrum (framework : FirasFramework T) : Prop :=
  framework.backgroundDetectedAt
      framework.microwaveMonopole framework.fullMissionRegime ∧
    framework.monopoleFitsPlanckSpectrumAt
        framework.monopoleSpectrum framework.planckSpectrum
          framework.selectedTemperature framework.fullMissionRegime ∧
      framework.weightedResidualWithinBoundAt
        framework.monopoleSpectrum framework.planckSpectrum
          framework.fullUncertainty framework.fullMissionRegime ∧
        framework.SelectedLinearFitFormulaAt

/--
The blackbody calculation retains the printed Section 6 linear fit, not only
the name of a successful Planck fit.
-/
theorem detected_monopole_and_fit_retain_equation_three_linear_formula
    (framework : FirasFramework T)
    (detected : framework.backgroundDetectedAt
      framework.microwaveMonopole framework.fullMissionRegime)
    (calculation : framework.BlackbodySpectrumCalculation) :
    framework.SelectedLinearFitFormulaAt :=
  (calculation detected).2.2

theorem detected_monopole_and_fit_establish_blackbody_spectrum
    (framework : FirasFramework T)
    (detected : framework.backgroundDetectedAt
      framework.microwaveMonopole framework.fullMissionRegime)
    (calculation : framework.BlackbodySpectrumCalculation)
    (sourceFormula : framework.SelectedLinearFitFormulaAt) :
    framework.EstablishedBlackbodySpectrum := by
  rcases calculation detected with ⟨fit, bound, _calculatedFormula⟩
  exact ⟨detected, fit, bound, sourceFormula⟩

/--
The blackbody result exposes the actual Section 6 fit boundary: a nonempty
frequency domain, a Planck-plus-residual equation at every fitted frequency,
and the reported sub-50-ppm weighted residual bound.
-/
theorem blackbody_result_retains_residual_fit_and_sub_fifty_ppm_bound
    (framework : FirasFramework T)
    (blackbody : framework.EstablishedBlackbodySpectrum) :
    framework.frequencyInFitAt framework.selectedFitFrequency
        framework.fullMissionRegime ∧
      (∀ frequency,
        framework.frequencyInFitAt frequency framework.fullMissionRegime →
          framework.spectrumIntensityValueAt framework.monopoleSpectrum
              frequency =
              framework.planckIntensityValueAt framework.selectedTemperature
                  frequency +
                framework.fitResidualValueAt framework.monopoleSpectrum
                  framework.planckSpectrum frequency ∧
            framework.spectrumIntensityValueAt framework.planckSpectrum
                frequency =
              framework.planckIntensityValueAt framework.selectedTemperature
                frequency) ∧
        0 < framework.peakBrightnessValueAt framework.planckSpectrum
            framework.selectedTemperature ∧
          0 ≤ framework.weightedResidualRmsValueAt framework.monopoleSpectrum
              framework.planckSpectrum framework.fullUncertainty ∧
            framework.weightedResidualRmsValueAt framework.monopoleSpectrum
                framework.planckSpectrum framework.fullUncertainty /
                  framework.peakBrightnessValueAt framework.planckSpectrum
                    framework.selectedTemperature <
              (50 : Real) / 1000000 := by
  have fit := blackbody.2.1
  have bound := blackbody.2.2.1
  exact
    ⟨fit.2.2.2.2.1, fit.2.2.2.2.2,
      bound.2.2.2.2.1, bound.2.2.2.2.2.1,
      bound.2.2.2.2.2.2⟩

/-- The established blackbody route exposes the selected equation-(3) package. -/
theorem blackbody_result_retains_equation_three_linear_fit_formula
    (framework : FirasFramework T)
    (blackbody : framework.EstablishedBlackbodySpectrum) :
    framework.SelectedLinearFitFormulaAt :=
  blackbody.2.2.2

def TemperatureScaleCalculation (framework : FirasFramework T) : Prop :=
  framework.thermometryTemperatureCalculatedAt
      framework.externalBlackbodyCalibrator framework.selectedTemperature
        framework.fullUncertainty framework.fullMissionRegime ∧
    framework.colorTemperatureCalculatedAt
        framework.monopoleSpectrum framework.selectedTemperature
          framework.fullUncertainty framework.fullMissionRegime ∧
      framework.dipoleTemperatureCalculatedAt
          framework.dipoleSpectrum framework.selectedTemperature
            framework.fullUncertainty framework.fullMissionRegime ∧
        framework.temperatureMethodsConsistentWithinSystematicsAt
            framework.selectedTemperature framework.fullUncertainty
              framework.fullMissionRegime ∧
          framework.temperatureUncertaintyDominatedBySystematicsAt
              framework.selectedTemperature framework.fullUncertainty
                framework.fullMissionRegime ∧
            framework.reportedTemperatureUncertaintyNotTrueStatisticalAt
                framework.selectedTemperature framework.fullUncertainty
                  framework.fullMissionRegime ∧
              framework.additionalTemperatureSystematicsRemainAt
                framework.selectedTemperature framework.fullUncertainty
                  framework.fullMissionRegime ∧
                FirasTemperatureMethodReadout.HasSourceTemperatureAssessment
                  framework.temperatureMethodReadout

theorem temperature_calculation_retains_three_printed_correlated_methods
    (framework : FirasFramework T)
    (calculation : framework.TemperatureScaleCalculation) :
    framework.temperatureMethodReadout.HasSourceTemperatureAssessment := by
  rcases calculation with
    ⟨_thermometry, _color, _dipole, _consistent, _dominated,
      _notStatistical, _openSystematics, sourceMethods⟩
  exact sourceMethods

/-!
## Recorded mathematical temperature and physical CMBR value

Source anchor: Fixsen et al. 1996, Sections 3-5 and 8. The calibrated FIRAS
spectra are recorded and spatially separated before the monopole is fit by a
Planck spectrum. Section 4 then compares external-calibrator thermometry,
color temperature, and dipole-spectrum temperature. The adopted value retains
the paper's systematics-dominated, nonstatistical qualification.
-/

structure CMBRTemperatureFunctional (Description : Type uDescription) where
  description : Description

def selectedCMBRTemperatureFunctional
    (framework : FirasFramework T) :
    CMBRTemperatureFunctional T.Description where
  description := framework.selectedDescription

def toCMBRTemperatureRepresentationContext
    (framework : FirasFramework T) :
    QuantityRepresentationContext
      T.Observation T.Background T.RawSignal T.Background
        (CMBRTemperatureFunctional T.Description) T.Temperature T.Temperature
          T.Regime where
  physicallyHasValueAt :=
    fun physicalQuantity background observation temperature regime =>
      physicalQuantity = background ∧
        observation = framework.fullLowFrequencyObservation ∧
          framework.physicallyHasTemperatureAt background temperature regime
  mathematicalStateAdmissibleAt := fun rawSignal regime =>
    rawSignal = framework.calibratedSkySpectra ∧
      framework.rawSignalRecordedAt
        framework.fullLowFrequencyObservation rawSignal regime
  mathematicalQuantityAdmissibleAt := fun functional regime =>
    functional.description = framework.selectedDescription ∧
      framework.validity.validAt functional.description regime
  representsStateAt := fun rawSignal background observation regime =>
    rawSignal = framework.calibratedSkySpectra ∧
      background = framework.microwaveMonopole ∧
        observation = framework.fullLowFrequencyObservation ∧
          framework.backgroundSeparatedAt
              rawSignal framework.galacticAndInstrumentComponents background
                regime ∧
            framework.backgroundDetectedAt background regime ∧
              framework.monopoleFitsPlanckSpectrumAt
                framework.monopoleSpectrum framework.planckSpectrum
                  framework.selectedTemperature regime
  representsQuantityAt := fun functional background observation regime =>
    functional.description = framework.selectedDescription ∧
      background = framework.microwaveMonopole ∧
        observation = framework.fullLowFrequencyObservation ∧
          framework.validity.validAt functional.description regime
  assignsValueAt := fun functional rawSignal temperature regime =>
    functional.description = framework.selectedDescription ∧
      rawSignal = framework.calibratedSkySpectra ∧
        temperature = framework.selectedTemperature ∧
          framework.thermometryTemperatureCalculatedAt
              framework.externalBlackbodyCalibrator temperature
                framework.fullUncertainty regime ∧
            framework.colorTemperatureCalculatedAt
                framework.monopoleSpectrum temperature
                  framework.fullUncertainty regime ∧
              framework.dipoleTemperatureCalculatedAt
                  framework.dipoleSpectrum temperature
                    framework.fullUncertainty regime ∧
                framework.temperatureMethodsConsistentWithinSystematicsAt
                    temperature framework.fullUncertainty regime ∧
                  framework.temperatureUncertaintyDominatedBySystematicsAt
                      temperature framework.fullUncertainty regime ∧
                    framework.reportedTemperatureUncertaintyNotTrueStatisticalAt
                        temperature framework.fullUncertainty regime ∧
                      framework.additionalTemperatureSystematicsRemainAt
                        temperature framework.fullUncertainty regime
  representsValueAt :=
    fun mathematicalValue physicalValue _functional _background _regime =>
      mathematicalValue = physicalValue

theorem full_mission_temperature_functional_is_value_bearing
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup)
    (detection :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel)
    (blackbody : framework.EstablishedBlackbodySpectrum)
    (temperature : framework.TemperatureScaleCalculation) :
    framework.toCMBRTemperatureRepresentationContext
      |>.ValueBearingRepresentationAt
        framework.selectedCMBRTemperatureFunctional
          framework.microwaveMonopole framework.fullLowFrequencyObservation
            framework.fullMissionRegime := by
  rcases setup with
    ⟨valid, _observes, _differential, _reference, _black, _null, _full,
      rawRecorded, _contaminants, _checks, _sourceCalibration⟩
  have separated :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_separated_background detection
  have detected :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_background_detection detection
  rcases temperature with
    ⟨thermometry, color, dipole, consistent, dominated, notStatistical,
      additionalSystematics, _sourceMethods⟩
  exact
    ⟨framework.calibratedSkySpectra, framework.microwaveMonopole,
      framework.selectedTemperature, framework.selectedTemperature,
      ⟨⟨⟨rfl, rawRecorded⟩, ⟨rfl, valid⟩,
          ⟨rfl, rfl, rfl, separated, detected, blackbody.2.1⟩,
            ⟨rfl, rfl, rfl, valid⟩⟩,
        ⟨rfl, rfl, rfl, thermometry, color, dipole, consistent, dominated,
          notStatistical, additionalSystematics⟩,
        rfl⟩⟩

abbrev FirasObservationProcedure (Observation : Type uObservation) :=
  CalibratedResidualObservationProcedure Observation

def toOperationalAccessContext
    (framework : FirasFramework T) :
    PhysicsLogic.Philosophy.Observability.OperationalAccessContext
      T.Observation T.Background (FirasObservationProcedure T.Observation)
        T.Instrument Unit T.Regime :=
  framework.sharedBackgroundModel.toOperationalAccessContext

def toMeasurementPerformanceContext
    (framework : FirasFramework T) :
    PhysicsLogic.Philosophy.Observability.MeasurementPerformanceContext
      T.Observation T.Background (FirasObservationProcedure T.Observation)
        Unit T.Regime :=
  framework.sharedBackgroundModel.toMeasurementPerformanceContext

def toOperationalValueContext
    (framework : FirasFramework T) :
    OperationalValueContext
      T.Observation T.Background T.RawSignal T.Background
        (CMBRTemperatureFunctional T.Description) T.Temperature T.Temperature
          (FirasObservationProcedure T.Observation) T.Instrument Unit T.Regime :=
  framework.sharedBackgroundModel.toOperationalValueContext
    framework.toCMBRTemperatureRepresentationContext

def RecordedCMBRTemperatureEstimate
    (framework : FirasFramework T) : Prop :=
  framework.toOperationalValueContext.RecordedMeasurementAssignmentAt
    () framework.calibratedSkySpectra framework.microwaveMonopole
      framework.selectedCMBRTemperatureFunctional framework.microwaveMonopole
        framework.selectedTemperature framework.selectedTemperature
          framework.fullLowFrequencyObservation framework.fullMissionRegime

def EstablishedTemperatureScale (framework : FirasFramework T) : Prop :=
  framework.TemperatureScaleCalculation ∧
    framework.RecordedCMBRTemperatureEstimate

theorem recorded_cmbr_temperature_iff_shared_assignment
    (framework : FirasFramework T) :
    framework.RecordedCMBRTemperatureEstimate ↔
      framework.toOperationalValueContext.RecordedMeasurementAssignmentAt
        () framework.calibratedSkySpectra framework.microwaveMonopole
          framework.selectedCMBRTemperatureFunctional
            framework.microwaveMonopole framework.selectedTemperature
              framework.selectedTemperature
                framework.fullLowFrequencyObservation
                  framework.fullMissionRegime :=
  Iff.rfl

/-- This strengthening needs independent exact assignment soundness; the
Section 4 systematics summary does not supply it. -/
theorem recorded_estimate_and_faithfulness_establish_exact_cmbr_value
    (framework : FirasFramework T)
    (recorded : framework.RecordedCMBRTemperatureEstimate)
    (faithful : framework.toCMBRTemperatureRepresentationContext.FaithfullyRepresentsAt
      framework.selectedCMBRTemperatureFunctional framework.microwaveMonopole
        framework.fullLowFrequencyObservation framework.fullMissionRegime) :
    framework.toOperationalValueContext.OperationallyEstablishedValueAt
      () framework.calibratedSkySpectra framework.microwaveMonopole
        framework.selectedCMBRTemperatureFunctional framework.microwaveMonopole
          framework.selectedTemperature framework.selectedTemperature
            framework.fullLowFrequencyObservation framework.fullMissionRegime :=
  faithful_recorded_measurement_establishes_operational_value
    framework.toOperationalValueContext () framework.calibratedSkySpectra
      framework.microwaveMonopole framework.selectedCMBRTemperatureFunctional
        framework.microwaveMonopole framework.selectedTemperature
          framework.selectedTemperature framework.fullLowFrequencyObservation
            framework.fullMissionRegime recorded faithful

theorem calibrated_full_mission_records_cmbr_temperature_estimate
    (framework : FirasFramework T)
    (setup : framework.FirasObservationSetup)
    (detection :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel)
    (blackbody : framework.EstablishedBlackbodySpectrum)
    (temperature : framework.TemperatureScaleCalculation) :
    framework.RecordedCMBRTemperatureEstimate := by
  rcases setup with
    ⟨valid, _observes, _differential, _reference, _black, _null, _full,
      rawRecorded, _contaminants, _checks, _sourceCalibration⟩
  have separated :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_separated_background detection
  have detected :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_background_detection detection
  rcases temperature with
    ⟨thermometry, color, dipole, consistent, dominated, notStatistical,
      additionalSystematics, _sourceMethods⟩
  have assigned :
      framework.toCMBRTemperatureRepresentationContext
        |>.AssignedRepresentedValueAt
          framework.calibratedSkySpectra framework.microwaveMonopole
            framework.selectedCMBRTemperatureFunctional
              framework.microwaveMonopole framework.selectedTemperature
                framework.selectedTemperature
                  framework.fullLowFrequencyObservation
                    framework.fullMissionRegime :=
    ⟨⟨⟨rfl, rawRecorded⟩, ⟨rfl, valid⟩,
        ⟨rfl, rfl, rfl, separated, detected, blackbody.2.1⟩,
          ⟨rfl, rfl, rfl, valid⟩⟩,
      ⟨rfl, rfl, rfl, thermometry, color, dipole, consistent, dominated,
        notStatistical, additionalSystematics⟩,
      rfl⟩
  have nonvacuous :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exhibits_nonvacuous_calibrated_residual_background_detection
        detection
  exact
    framework.sharedBackgroundModel
      |>.nonvacuous_detection_realizes_selected_recorded_measurement_assignment
        framework.toCMBRTemperatureRepresentationContext
          framework.selectedCMBRTemperatureFunctional
            framework.selectedTemperature framework.selectedTemperature
              nonvacuous assigned

theorem temperature_calculation_and_recorded_estimate_establish_scale
    (framework : FirasFramework T)
    (calculation : framework.TemperatureScaleCalculation)
    (operational : framework.RecordedCMBRTemperatureEstimate) :
    framework.EstablishedTemperatureScale :=
  ⟨calculation, operational⟩

inductive TemperatureUncertaintySource where
  | statisticalCovariance
  | analysisVariation
  | temperatureMethodConsistency
  | additionalSystematics
deriving DecidableEq, Repr

def selectedTemperatureUncertaintySource
    (source : TemperatureUncertaintySource) : Prop :=
  match source with
  | .statisticalCovariance => True
  | .analysisVariation => True
  | .temperatureMethodConsistency => True
  | .additionalSystematics => False

/--
The adopted FIRAS temperature uncertainty combines covariance, variation
across analyses, and agreement among three temperature methods. The paper
also says that the summary is not a true statistical uncertainty and that
additional systematic errors apparently remain.
-/
def toTemperatureUncertaintyAssessmentContext
    (framework : FirasFramework T) :
    UncertaintyAssessmentContext
      T.Temperature T.CheckSuite T.Uncertainty TemperatureUncertaintySource
        T.Regime where
  resultEstablishedAt := fun temperature regime =>
    temperature = framework.selectedTemperature /\
      regime = framework.fullMissionRegime /\
        framework.thermometryTemperatureCalculatedAt
            framework.externalBlackbodyCalibrator temperature
              framework.fullUncertainty regime /\
          framework.colorTemperatureCalculatedAt
              framework.monopoleSpectrum temperature framework.fullUncertainty
                regime /\
            framework.dipoleTemperatureCalculatedAt
              framework.dipoleSpectrum temperature framework.fullUncertainty
                regime
  uncertaintyAssignedAt := fun uncertainty temperature regime =>
    uncertainty = framework.fullUncertainty /\
      temperature = framework.selectedTemperature /\
        regime = framework.fullMissionRegime /\
          framework.temperatureUncertaintyDominatedBySystematicsAt
            temperature uncertainty regime
  sourceRelevantAt := fun _source assessment temperature regime =>
    assessment = framework.alternateAnalysisSuite /\
      temperature = framework.selectedTemperature /\
        regime = framework.fullMissionRegime
  sourceAssessedAt := fun source assessment uncertainty temperature regime =>
    match source with
    | .statisticalCovariance =>
        assessment = framework.alternateAnalysisSuite /\
          uncertainty = framework.fullUncertainty /\
            temperature = framework.selectedTemperature /\
              regime = framework.fullMissionRegime /\
                framework.varianceAndCovarianceCalculatedAt
                  framework.calibratedSkySpectra uncertainty regime
    | .analysisVariation =>
        assessment = framework.alternateAnalysisSuite /\
          uncertainty = framework.fullUncertainty /\
            temperature = framework.selectedTemperature /\
              regime = framework.fullMissionRegime /\
                framework.systematicCloudDefinesUncertaintyAt
                  assessment framework.microwaveMonopole uncertainty regime
    | .temperatureMethodConsistency =>
        assessment = framework.alternateAnalysisSuite /\
          uncertainty = framework.fullUncertainty /\
            temperature = framework.selectedTemperature /\
              regime = framework.fullMissionRegime /\
                framework.temperatureMethodsConsistentWithinSystematicsAt
                    temperature uncertainty regime /\
                  framework.temperatureUncertaintyDominatedBySystematicsAt
                    temperature uncertainty regime
    | .additionalSystematics => False
  resultStableUnderAssessmentAt :=
    fun assessment uncertainty temperature regime =>
      assessment = framework.alternateAnalysisSuite /\
        uncertainty = framework.fullUncertainty /\
          temperature = framework.selectedTemperature /\
            regime = framework.fullMissionRegime /\
              framework.temperatureMethodsConsistentWithinSystematicsAt
                temperature uncertainty regime
  sourceUnquantifiedAt := fun source assessment temperature regime =>
    match source with
    | .statisticalCovariance => False
    | .analysisVariation => False
    | .temperatureMethodConsistency => False
    | .additionalSystematics =>
        assessment = framework.alternateAnalysisSuite /\
          temperature = framework.selectedTemperature /\
            regime = framework.fullMissionRegime /\
              framework.additionalTemperatureSystematicsRemainAt
                temperature framework.fullUncertainty regime
  statisticalCoverageLicensedAt := fun _ _ _ => False

theorem temperature_result_realizes_open_scoped_uncertainty_assessment
    (framework : FirasFramework T)
    (reduction : framework.EstablishedFullDataReduction)
    (detection :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel)
    (robustness : framework.AlternateAnalysisRobustnessCalculation)
    (temperature : framework.TemperatureScaleCalculation) :
    (framework.toTemperatureUncertaintyAssessmentContext
      |>.OpenScopedUncertaintyAssessmentAt
        selectedTemperatureUncertaintySource framework.alternateAnalysisSuite
          framework.fullUncertainty framework.selectedTemperature
            framework.fullMissionRegime) /\
      framework.reportedTemperatureUncertaintyNotTrueStatisticalAt
          framework.selectedTemperature framework.fullUncertainty
            framework.fullMissionRegime /\
        Not (framework.toTemperatureUncertaintyAssessmentContext
          |>.StatisticallyLicensedUncertaintyAssessmentAt
            selectedTemperatureUncertaintySource
              framework.alternateAnalysisSuite framework.fullUncertainty
                framework.selectedTemperature framework.fullMissionRegime) := by
  have separated :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_separated_background detection
  have assigned :=
    framework.toCalibratedResidualBackgroundContext
      |>.established_detection_exposes_assigned_uncertainty detection
  rcases robustness reduction.1 separated assigned with
    ⟨_checked, cloud, _applied, _stableResidual, _insufficient⟩
  rcases temperature with
    ⟨thermometry, color, dipole, consistent, dominated, notStatistical,
      additionalSystematics, _sourceMethods⟩
  have selectedSources :
      framework.toTemperatureUncertaintyAssessmentContext
        |>.SelectedSourcesAssessedAt
          selectedTemperatureUncertaintySource
            framework.alternateAnalysisSuite framework.fullUncertainty
              framework.selectedTemperature framework.fullMissionRegime := by
    constructor
    · constructor
      · exact ⟨.statisticalCovariance, trivial⟩
      · intro _source _selected
        exact ⟨rfl, rfl, rfl⟩
    · intro source selected
      cases source with
      | statisticalCovariance =>
          exact ⟨rfl, rfl, rfl, rfl, reduction.2.2.2.1⟩
      | analysisVariation =>
          exact ⟨rfl, rfl, rfl, rfl, cloud⟩
      | temperatureMethodConsistency =>
          exact ⟨rfl, rfl, rfl, rfl, consistent, dominated⟩
      | additionalSystematics =>
          exact False.elim selected
  have scopedAssessment :
      framework.toTemperatureUncertaintyAssessmentContext
        |>.ScopedUncertaintyAssessmentAt
          selectedTemperatureUncertaintySource
            framework.alternateAnalysisSuite framework.fullUncertainty
              framework.selectedTemperature framework.fullMissionRegime :=
    ⟨⟨rfl, rfl, thermometry, color, dipole⟩,
      ⟨rfl, rfl, rfl, dominated⟩,
      selectedSources,
      ⟨rfl, rfl, rfl, rfl, consistent⟩⟩
  have openAssessment :
      framework.toTemperatureUncertaintyAssessmentContext
        |>.OpenScopedUncertaintyAssessmentAt
          selectedTemperatureUncertaintySource
            framework.alternateAnalysisSuite framework.fullUncertainty
              framework.selectedTemperature framework.fullMissionRegime :=
    ⟨scopedAssessment,
      ⟨.additionalSystematics, ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, additionalSystematics⟩⟩⟩
  refine ⟨openAssessment, notStatistical, ?_⟩
  intro licensed
  exact licensed.2

def DipoleAnalysisCalculation (framework : FirasFramework T) : Prop :=
  framework.dipolePlanckDerivativeFitCalculatedAt
      framework.dipoleSpectrum framework.selectedDipole
        framework.selectedTemperature framework.fullMissionRegime ∧
    framework.dipoleDirectionAndAmplitudeCalculatedAt
        framework.selectedDipole framework.fullUncertainty
          framework.fullMissionRegime ∧
      framework.dipoleAgreesWithIndependentDmrAt
          framework.selectedDipole framework.fullUncertainty
            framework.fullMissionRegime ∧
        framework.dopplerInterpretationConsistentAt
          framework.selectedDipole framework.fullMissionRegime ∧
          framework.dipoleMeasurementReadout.HasSourceDipoleMeasurement ∧
            FirasDipoleMeasurementReadout.HasImportedDopplerSpeedInference
              framework.dipoleMeasurementReadout

theorem dipole_analysis_retains_printed_beam_correction_and_speed_bridge
    (framework : FirasFramework T)
    (calculation : framework.DipoleAnalysisCalculation) :
    framework.dipoleMeasurementReadout.HasSourceDipoleMeasurement ∧
      framework.dipoleMeasurementReadout.HasImportedDopplerSpeedInference := by
  rcases calculation with
    ⟨_fit, _direction, _agreement, _interpretation,
      sourceDipole, speedBridge⟩
  exact ⟨sourceDipole, speedBridge⟩

def DistortionLimitCalculation (framework : FirasFramework T) : Prop :=
  framework.EstablishedBlackbodySpectrum ->
    framework.chemicalPotentialLimitCalculatedAt
        framework.monopoleSpectrum framework.chemicalPotentialDistortion
          framework.fullUncertainty framework.fullMissionRegime ∧
      framework.comptonizationLimitCalculatedAt
          framework.monopoleSpectrum framework.comptonDistortion
            framework.fullUncertainty framework.fullMissionRegime ∧
        framework.residualGalacticContaminationRetainedAt
          framework.monopoleSpectrum framework.fullUncertainty
            framework.fullMissionRegime ∧
          framework.SelectedDistortionFormulaAt ∧
            framework.distortionEpochReadout.HasSourceDistortionMeasurement

def EstablishedDistortionLimits (framework : FirasFramework T) : Prop :=
  framework.EstablishedBlackbodySpectrum ∧
    framework.chemicalPotentialLimitCalculatedAt
        framework.monopoleSpectrum framework.chemicalPotentialDistortion
          framework.fullUncertainty framework.fullMissionRegime ∧
      framework.comptonizationLimitCalculatedAt
          framework.monopoleSpectrum framework.comptonDistortion
            framework.fullUncertainty framework.fullMissionRegime ∧
        framework.residualGalacticContaminationRetainedAt
          framework.monopoleSpectrum framework.fullUncertainty
            framework.fullMissionRegime ∧
          framework.SelectedDistortionFormulaAt ∧
            framework.distortionEpochReadout.HasSourceDistortionMeasurement

/--
The distortion calculation retains Fixsen et al.'s equations (4)-(7), not
only the names of chemical-potential and Comptonization limits.
-/
theorem blackbody_result_and_distortion_fits_retain_equations_four_through_seven
    (framework : FirasFramework T)
    (blackbody : framework.EstablishedBlackbodySpectrum)
    (calculation : framework.DistortionLimitCalculation) :
    framework.SelectedDistortionFormulaAt :=
  (calculation blackbody).2.2.2.1

theorem blackbody_result_and_distortion_fits_establish_limits
    (framework : FirasFramework T)
    (blackbody : framework.EstablishedBlackbodySpectrum)
    (calculation : framework.DistortionLimitCalculation)
    (sourceFormula : framework.SelectedDistortionFormulaAt) :
    framework.EstablishedDistortionLimits := by
  rcases calculation blackbody with
    ⟨chemical, compton, residual, _calculatedFormula, sourceEpochs⟩
  exact ⟨blackbody, chemical, compton, residual, sourceFormula, sourceEpochs⟩

/-- The established distortion route exposes equations (4)-(7). -/
theorem distortion_result_retains_equations_four_through_seven_formula
    (framework : FirasFramework T)
    (limits : framework.EstablishedDistortionLimits) :
    framework.SelectedDistortionFormulaAt :=
  limits.2.2.2.2.1

theorem distortion_result_retains_separate_source_redshift_epochs
    (framework : FirasFramework T)
    (limits : framework.EstablishedDistortionLimits) :
    framework.distortionEpochReadout.HasSourceDistortionMeasurement := by
  rcases limits with
    ⟨_blackbody, _chemical, _compton, _foreground,
      _sourceFormula, sourceEpochs⟩
  exact sourceEpochs

def EnergyReleaseInterpretationCalculation
    (framework : FirasFramework T) : Prop :=
  framework.EstablishedDistortionLimits ->
    framework.wrightEnergyReleaseInterpretationImportedAt
        framework.chemicalPotentialDistortion framework.comptonDistortion
          framework.allowedEnergyRelease framework.fullMissionRegime ->
      framework.energyReleaseBoundInterpretedAt
        framework.allowedEnergyRelease framework.fullMissionRegime ∧
        FirasDistortionEpochReadout.HasImportedEpochDependentEnergyConversions
          framework.distortionEpochReadout

def EnergyReleaseInterpretationAssessment
    (framework : FirasFramework T) : Prop :=
  framework.EstablishedDistortionLimits ∧
    framework.wrightEnergyReleaseInterpretationImportedAt
        framework.chemicalPotentialDistortion framework.comptonDistortion
          framework.allowedEnergyRelease framework.fullMissionRegime ∧
      framework.energyReleaseBoundInterpretedAt
        framework.allowedEnergyRelease framework.fullMissionRegime ∧
        FirasDistortionEpochReadout.HasImportedEpochDependentEnergyConversions
          framework.distortionEpochReadout

theorem distortion_limits_and_imported_bridge_bound_energy_release
    (framework : FirasFramework T)
    (limits : framework.EstablishedDistortionLimits)
    (imported : framework.wrightEnergyReleaseInterpretationImportedAt
      framework.chemicalPotentialDistortion framework.comptonDistortion
        framework.allowedEnergyRelease framework.fullMissionRegime)
    (calculation : framework.EnergyReleaseInterpretationCalculation) :
    framework.EnergyReleaseInterpretationAssessment := by
  rcases calculation limits imported with ⟨bound, conversions⟩
  exact ⟨limits, imported, bound, conversions⟩

theorem energy_release_result_retains_epoch_dependent_wright_conversions
    (framework : FirasFramework T)
    (assessment : framework.EnergyReleaseInterpretationAssessment) :
    framework.distortionEpochReadout
      |>.HasImportedEpochDependentEnergyConversions := by
  rcases assessment with
    ⟨_limits, _imported, _interpreted, conversions⟩
  exact conversions

def CompletePaperResult (framework : FirasFramework T) : Prop :=
  framework.EstablishedFullDataReduction ∧
    (framework.toCalibratedResidualBackgroundContext
      |>.EstablishedCalibratedResidualBackgroundDetectionAt
        framework.sharedBackgroundModel) ∧
      framework.EstablishedBlackbodySpectrum ∧
        framework.EstablishedTemperatureScale ∧
          framework.DipoleAnalysisCalculation ∧
            framework.EstablishedDistortionLimits ∧
              framework.EnergyReleaseInterpretationAssessment ∧
                framework.externalCalibratorFullAccountDeferredAt
                  framework.externalBlackbodyCalibrator
                    framework.fullMissionRegime

def withPhysicalTemperatureRelation
    (framework : FirasFramework T)
    (relation : T.Background -> T.Temperature -> T.Regime -> Prop) :
    FirasFramework T :=
  { framework with physicallyHasTemperatureAt := relation }

theorem recorded_estimate_does_not_depend_on_exact_physical_temperature
    (framework : FirasFramework T)
    (relation : T.Background -> T.Temperature -> T.Regime -> Prop) :
    (framework.withPhysicalTemperatureRelation relation).RecordedCMBRTemperatureEstimate ↔
      framework.RecordedCMBRTemperatureEstimate :=
  Iff.rfl

theorem complete_result_does_not_depend_on_exact_physical_temperature
    (framework : FirasFramework T)
    (relation : T.Background -> T.Temperature -> T.Regime -> Prop) :
    (framework.withPhysicalTemperatureRelation relation).CompletePaperResult ↔
      framework.CompletePaperResult :=
  Iff.rfl

theorem recorded_estimate_allows_a_distinct_physical_temperature
    (framework : FirasFramework T)
    (recorded : framework.RecordedCMBRTemperatureEstimate)
    (other : T.Temperature) (distinct : other ≠ framework.selectedTemperature) :
    let alternative := framework.withPhysicalTemperatureRelation
      (fun background value regime => background = framework.microwaveMonopole ∧
        value = other ∧ regime = framework.fullMissionRegime)
    alternative.RecordedCMBRTemperatureEstimate ∧
      alternative.physicallyHasTemperatureAt framework.microwaveMonopole
        other framework.fullMissionRegime ∧
      ¬alternative.toOperationalValueContext.OperationallyEstablishedValueAt
        () framework.calibratedSkySpectra framework.microwaveMonopole
          framework.selectedCMBRTemperatureFunctional framework.microwaveMonopole
            framework.selectedTemperature framework.selectedTemperature
              framework.fullLowFrequencyObservation framework.fullMissionRegime := by
  refine ⟨recorded, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro established
  rcases established.2 with ⟨_quantity, _observation, _background, equals, _regime⟩
  exact distinct equals.symm

theorem independent_routes_establish_complete_fixsen_result
    (framework : FirasFramework T)
    (reduction : framework.EstablishedFullDataReduction)
    (detection :
      framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          framework.sharedBackgroundModel)
    (blackbody : framework.EstablishedBlackbodySpectrum)
    (temperature : framework.EstablishedTemperatureScale)
    (dipole : framework.DipoleAnalysisCalculation)
    (distortions : framework.EstablishedDistortionLimits)
    (interpretation : framework.EnergyReleaseInterpretationAssessment)
    (deferred : framework.externalCalibratorFullAccountDeferredAt
      framework.externalBlackbodyCalibrator framework.fullMissionRegime) :
    framework.CompletePaperResult :=
  ⟨reduction, detection, blackbody, temperature, dipole, distortions,
    interpretation, deferred⟩

namespace Countermodels

/--
A value-level fit report with a small but nonzero residual.  It witnesses why
the paper's “well fit” conclusion must not be upgraded to exact blackbody
equality.
-/
structure BlackbodyResidualValueReport where
  measuredIntensity : Real
  planckIntensity : Real
  residualIntensity : Real
  weightedRmsResidual : Real
  peakBrightness : Real

def satisfiesPlanckPlusResidualEquation
    (report : BlackbodyResidualValueReport) : Prop :=
  report.measuredIntensity =
    report.planckIntensity + report.residualIntensity

def hasSubFiftyPpmResidual
    (report : BlackbodyResidualValueReport) : Prop :=
  0 < report.peakBrightness ∧
    0 ≤ report.weightedRmsResidual ∧
      report.weightedRmsResidual / report.peakBrightness <
        (50 : Real) / 1000000

def isExactBlackbodyAtReportedFrequency
    (report : BlackbodyResidualValueReport) : Prop :=
  report.measuredIntensity = report.planckIntensity

def nonzeroSmallResidualReport : BlackbodyResidualValueReport where
  measuredIntensity := 1000001
  planckIntensity := 1000000
  residualIntensity := 1
  weightedRmsResidual := 1
  peakBrightness := 1000000

theorem sub_fifty_ppm_residual_does_not_supply_exact_blackbody_equality :
    satisfiesPlanckPlusResidualEquation nonzeroSmallResidualReport ∧
      hasSubFiftyPpmResidual nonzeroSmallResidualReport ∧
        ¬isExactBlackbodyAtReportedFrequency nonzeroSmallResidualReport := by
  norm_num [satisfiesPlanckPlusResidualEquation,
    hasSubFiftyPpmResidual, isExactBlackbodyAtReportedFrequency,
    nonzeroSmallResidualReport]

/- Table 4 and Section 4 retain the observed residual, per-bin uncertainty,
   nonzero Galactic foreground, and systematics-qualified temperature.
   The figure's approximate peak is only a finite scale witness. -/
structure ReportedFirasMonopoleBin where
  frequencyInverseCentimetersValue : Real
  residualKilojanskysPerSteradianValue : Real
  oneSigmaUncertaintyKilojanskysPerSteradianValue : Real
  galacticPoleKilojanskysPerSteradianValue : Real
  approximatePeakKilojanskysPerSteradianValue : Real
  selectedTemperatureKelvinValue : Real
  temperatureUncertaintyKelvinValue : Real
  temperatureConfidencePercentValue : Real

def HasReportedTableFourMonopoleBinAt
    (report : ReportedFirasMonopoleBin) : Prop :=
  report.frequencyInverseCentimetersValue = (227 / 100 : Real) ∧
    report.residualKilojanskysPerSteradianValue = (5 : Real) ∧
      report.oneSigmaUncertaintyKilojanskysPerSteradianValue = (14 : Real) ∧
        report.galacticPoleKilojanskysPerSteradianValue = (4 : Real)

def HasReportedSystematicTemperatureAt
    (report : ReportedFirasMonopoleBin) : Prop :=
  report.selectedTemperatureKelvinValue = (2728 / 1000 : Real) ∧
    report.temperatureUncertaintyKelvinValue = (4 / 1000 : Real) ∧
      report.temperatureConfidencePercentValue = (95 : Real)

def HasSourceScaleSmallResidualAt
    (report : ReportedFirasMonopoleBin) : Prop :=
  report.approximatePeakKilojanskysPerSteradianValue = (400000 : Real) ∧
    0 < report.approximatePeakKilojanskysPerSteradianValue ∧
      0 ≤ report.residualKilojanskysPerSteradianValue ∧
        report.residualKilojanskysPerSteradianValue /
            report.approximatePeakKilojanskysPerSteradianValue <
          (50 : Real) / 1000000

def RetainsReportedGalacticForegroundAt
    (report : ReportedFirasMonopoleBin) : Prop :=
  0 < report.galacticPoleKilojanskysPerSteradianValue

noncomputable def reportedFirasTableFourBin : ReportedFirasMonopoleBin where
  frequencyInverseCentimetersValue := 227 / 100
  residualKilojanskysPerSteradianValue := 5
  oneSigmaUncertaintyKilojanskysPerSteradianValue := 14
  galacticPoleKilojanskysPerSteradianValue := 4
  approximatePeakKilojanskysPerSteradianValue := 400000
  selectedTemperatureKelvinValue := 2728 / 1000
  temperatureUncertaintyKelvinValue := 4 / 1000
  temperatureConfidencePercentValue := 95

structure ReducedDistortionEnergyReleaseReadout where
  chemicalPotentialValue : Real
  chemicalPotential95PercentUpperBoundValue : Real
  comptonParameterValue : Real
  compton95PercentUpperBoundValue : Real
  confidencePercentValue : Real
  boseEinsteinEnergyReleaseFractionValue : Real
  comptonEnergyReleaseFractionValue : Real

def HasReportedNinetyFivePercentDistortionLimitsAt
    (readout : ReducedDistortionEnergyReleaseReadout) : Prop :=
  readout.chemicalPotential95PercentUpperBoundValue =
      (9 / 100000 : Real) ∧
    readout.compton95PercentUpperBoundValue =
        (15 / 1000000 : Real) ∧
      readout.confidencePercentValue = (95 : Real) ∧
        |readout.chemicalPotentialValue| <
            readout.chemicalPotential95PercentUpperBoundValue ∧
          |readout.comptonParameterValue| <
            readout.compton95PercentUpperBoundValue

def RealizesImportedWrightEnergyReleaseAt
    (readout : ReducedDistortionEnergyReleaseReadout) : Prop :=
  readout.boseEinsteinEnergyReleaseFractionValue =
      (71 / 100 : Real) * readout.chemicalPotentialValue ∧
    readout.comptonEnergyReleaseFractionValue =
      4 * readout.comptonParameterValue

noncomputable def distortionLimitsWithoutImportedEnergyRelease :
    ReducedDistortionEnergyReleaseReadout where
  chemicalPotentialValue := 1 / 100000
  chemicalPotential95PercentUpperBoundValue := 9 / 100000
  comptonParameterValue := 1 / 1000000
  compton95PercentUpperBoundValue := 15 / 1000000
  confidencePercentValue := 95
  boseEinsteinEnergyReleaseFractionValue := 0
  comptonEnergyReleaseFractionValue := 0

theorem detected_monopole_does_not_supply_blackbody_fit
    (framework : FirasFramework T)
    (_detected : framework.backgroundDetectedAt
      framework.microwaveMonopole framework.fullMissionRegime)
    (missing : ¬framework.monopoleFitsPlanckSpectrumAt
      framework.monopoleSpectrum framework.planckSpectrum
        framework.selectedTemperature framework.fullMissionRegime) :
    ¬framework.EstablishedBlackbodySpectrum := by
  intro established
  exact missing established.2.1

theorem missing_blackbody_fit_excludes_recorded_cmbr_estimate
    (framework : FirasFramework T)
    (missing : ¬framework.monopoleFitsPlanckSpectrumAt
      framework.monopoleSpectrum framework.planckSpectrum
        framework.selectedTemperature framework.fullMissionRegime) :
    ¬framework.RecordedCMBRTemperatureEstimate := by
  rintro ⟨_procedure, _apparatus, _measures, _implements, _access,
    _performanceMeasures, _performed, _rawRecord, assigned⟩
  exact missing assigned.1.2.2.1.2.2.2.2.2

theorem small_blackbody_residual_does_not_remove_galactic_qualification
    : HasReportedTableFourMonopoleBinAt reportedFirasTableFourBin ∧
        HasReportedSystematicTemperatureAt reportedFirasTableFourBin ∧
          HasSourceScaleSmallResidualAt reportedFirasTableFourBin ∧
            RetainsReportedGalacticForegroundAt reportedFirasTableFourBin := by
  norm_num [HasReportedTableFourMonopoleBinAt,
    HasReportedSystematicTemperatureAt, HasSourceScaleSmallResidualAt,
    RetainsReportedGalacticForegroundAt, reportedFirasTableFourBin]

theorem distortion_limits_do_not_supply_energy_release_interpretation
    : HasReportedNinetyFivePercentDistortionLimitsAt
          distortionLimitsWithoutImportedEnergyRelease ∧
        ¬RealizesImportedWrightEnergyReleaseAt
          distortionLimitsWithoutImportedEnergyRelease := by
  norm_num [HasReportedNinetyFivePercentDistortionLimitsAt,
    RealizesImportedWrightEnergyReleaseAt,
    distortionLimitsWithoutImportedEnergyRelease]

end Countermodels

end FirasFramework

end PhysicsLogic.Papers.FixsenEtAl1996
