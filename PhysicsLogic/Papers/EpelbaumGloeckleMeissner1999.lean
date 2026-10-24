import PhysicsLogic.Framework.EffectiveInteractionDynamics
import PhysicsLogic.Framework.PostCalibrationPrediction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Epelbaum-Gloeckle-Meissner 1999

Paper-local formalization of the logical organization of

E. Epelbaum, W. Gloeckle, and U.-G. Meissner,
*Nuclear forces from chiral Lagrangians using the method of unitary
transformation II: The two-nucleon system* (1999).

The paper imports the finite-order chiral potential constructed in its Part I,
renormalizes and regulates it, iterates it in the Lippmann-Schwinger equation,
fits the contact interactions in selected low partial waves, and calculates
distinct scattering and deuteron observables. The mathematical integrations,
fits, and numerical solutions remain explicit theorem hypotheses.

The paper independently realizes two existing shared components:

* finite-order effective interaction followed by nonperturbative iteration;
* prediction of a target excluded from the calibration data.

Regulators, partial waves, deuteron observables, explicit Delta degrees of
freedom, numerical values, and the paper's scope judgments remain local.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999

open PhysicsLogic.Paradigm
open PhysicsLogic.Framework

universe u

inductive Order where
  | leading
  | nextToLeading
  | nextToNextToLeading
  | nextToNextToNextToLeading
deriving DecidableEq, Repr

inductive Regime where
  | lowEnergyCalibration
  | elasticPrediction
  | shortDistanceOutsideEFT
deriving DecidableEq, Repr

inductive Contribution where
  | onePionExchange
  | leadingContact
  | leadingTwoPionExchange
  | derivativeContact
  | subleadingTwoPionExchange
  | dimensionFourContact
deriving DecidableEq, Repr

inductive Potential where
  | leading
  | nextToLeading
  | nextToNextToLeading
  | nextToNextToLeadingWithDelta
deriving DecidableEq, Repr

inductive Regulator where
  | sharp
  | exponential
deriving DecidableEq, Repr

inductive Channel where
  | oneSZero
  | threeSOne
  | onePOne
  | threePZero
  | threePOne
  | threePTwo
  | epsilonOne
  | threeDOne
  | threeDThree
  | peripheral
deriving DecidableEq, Repr

inductive Calibration where
  | lowPartialWaveFit
  | effectiveRangeFit
deriving DecidableEq, Repr

inductive Target where
  | phaseShift (channel : Channel)
  | deuteronBindingEnergy
  | deuteronProperties
deriving DecidableEq, Repr

inductive TheoryRole where
  | iteratedChiralTwoNucleonEFT
deriving DecidableEq, Repr

inductive PhysicalSystem where
  | selectedLowEnergyTwoNucleonSystem
deriving DecidableEq, Repr

/--
The source-specific dynamics obtained from the regularized Lippmann-Schwinger
equations: low-energy two-nucleon scattering and bound-state dynamics.
-/
inductive FullDynamics where
  | lowEnergyScatteringAndBoundState
deriving DecidableEq, Repr

/-- Typed identity of Part II's regulated NNLO iteration route. -/
inductive EGM1999EffectiveInteractionDerivation where
  | renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution
deriving DecidableEq, Repr

/-- Typed name for EGM's post-calibration higher-partial-wave route. -/
inductive EGM1999PostCalibrationPredictionDerivation where
  | lowPartialWaveContactFitAndParameterFreeThreeDOnePrediction
deriving DecidableEq, Repr

/--
Author TeX equations (Vcon)-(VCend), the NNLO row of table LECs, and the
source's order-specific laboratory-energy and regulator choices. Displayed
leading coefficients use `10^4 GeV^-2`, derivative coefficients use
`10^4 GeV^-4`, and selected momenta are measured in GeV.
-/
structure ProjectedContactFormulaReadout where
  incomingMomentumValue : Real
  outgoingMomentumValue : Real
  oneSZeroLeadingCoefficientValue : Real
  oneSZeroDerivativeCoefficientValue : Real
  threeSOneLeadingCoefficientValue : Real
  threeSOneDerivativeCoefficientValue : Real
  onePOneCoefficientValue : Real
  threePOneCoefficientValue : Real
  threePZeroCoefficientValue : Real
  threePTwoCoefficientValue : Real
  sdMixingCoefficientValue : Real
  oneSZeroPotentialValue : Real
  threeSOnePotentialValue : Real
  onePOnePotentialValue : Real
  threePOnePotentialValue : Real
  threePZeroPotentialValue : Real
  threePTwoPotentialValue : Real
  dFromSPotentialValue : Real
  sFromDPotentialValue : Real
  sWaveChannelCountValue : Nat
  coefficientsPerSWaveValue : Nat
  pWaveChannelCountValue : Nat
  coefficientsPerPWaveValue : Nat
  mixingChannelCountValue : Nat
  coefficientsPerMixingChannelValue : Nat
  totalContactParameterCountValue : Nat
  nloCalibrationUpperBoundMeV : Real
  nnloCalibrationUpperBoundMeV : Real
  nloSharpCutoffMeV : Real
  nnloSharpCutoffMeV : Real
  nloExponentialCutoffMeV : Real
  nnloExponentialCutoffMeV : Real

namespace ProjectedContactFormulaReadout

def FormulaDomainAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  0 ≤ readout.incomingMomentumValue ∧
    0 ≤ readout.outgoingMomentumValue ∧
      0 < readout.nloSharpCutoffMeV ∧
        0 < readout.nnloSharpCutoffMeV ∧
          0 < readout.nloExponentialCutoffMeV ∧
            0 < readout.nnloExponentialCutoffMeV

/-- Equation (VC): each S wave has independent constant and two-derivative terms. -/
def SWaveContactFormulasAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.oneSZeroPotentialValue =
      readout.oneSZeroLeadingCoefficientValue +
        readout.oneSZeroDerivativeCoefficientValue *
          (readout.incomingMomentumValue ^ 2 +
            readout.outgoingMomentumValue ^ 2) ∧
    readout.threeSOnePotentialValue =
      readout.threeSOneLeadingCoefficientValue +
        readout.threeSOneDerivativeCoefficientValue *
          (readout.incomingMomentumValue ^ 2 +
            readout.outgoingMomentumValue ^ 2)

/-- Equation (VC): each of the four P waves carries one `C p p'` term. -/
def PWaveContactFormulasAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.onePOnePotentialValue =
      readout.onePOneCoefficientValue *
        readout.incomingMomentumValue * readout.outgoingMomentumValue ∧
    readout.threePOnePotentialValue =
        readout.threePOneCoefficientValue *
          readout.incomingMomentumValue * readout.outgoingMomentumValue ∧
      readout.threePZeroPotentialValue =
          readout.threePZeroCoefficientValue *
            readout.incomingMomentumValue * readout.outgoingMomentumValue ∧
        readout.threePTwoPotentialValue =
          readout.threePTwoCoefficientValue *
            readout.incomingMomentumValue * readout.outgoingMomentumValue

/-- Equation (VCend): the same coefficient multiplies `p'^2` and `p^2`. -/
def ReciprocalSDMixingFormulasAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.dFromSPotentialValue =
      readout.sdMixingCoefficientValue *
        readout.outgoingMomentumValue ^ 2 ∧
    readout.sFromDPotentialValue =
      readout.sdMixingCoefficientValue *
        readout.incomingMomentumValue ^ 2

/-- Two two-parameter S waves, four one-parameter P waves, one mixing term. -/
def NineContactChannelCountingAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.sWaveChannelCountValue = 2 ∧
    readout.coefficientsPerSWaveValue = 2 ∧
      readout.pWaveChannelCountValue = 4 ∧
        readout.coefficientsPerPWaveValue = 1 ∧
          readout.mixingChannelCountValue = 1 ∧
            readout.coefficientsPerMixingChannelValue = 1 ∧
              readout.totalContactParameterCountValue =
                readout.sWaveChannelCountValue *
                    readout.coefficientsPerSWaveValue +
                  readout.pWaveChannelCountValue *
                    readout.coefficientsPerPWaveValue +
                  readout.mixingChannelCountValue *
                    readout.coefficientsPerMixingChannelValue

/-- Original fit limits and the sharp and exponential examples are distinct. -/
def OrderSpecificCalibrationAndCutoffAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.nloCalibrationUpperBoundMeV = 50 ∧
    readout.nnloCalibrationUpperBoundMeV = 100 ∧
      readout.nloSharpCutoffMeV = 500 ∧
        readout.nnloSharpCutoffMeV = 875 ∧
          readout.nloExponentialCutoffMeV = 600 ∧
            readout.nnloExponentialCutoffMeV = 1050

/-- Unstarred NNLO row of the source table LECs, in its displayed units. -/
def PrintedNNLOSharpCoefficientsAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.oneSZeroLeadingCoefficientValue = -(4249 / 1000) ∧
    readout.oneSZeroDerivativeCoefficientValue = 11945 / 1000 ∧
      readout.threeSOneLeadingCoefficientValue = -(6508 / 1000) ∧
        readout.threeSOneDerivativeCoefficientValue = 11293 / 1000 ∧
          readout.onePOneCoefficientValue = -(2045 / 1000) ∧
            readout.threePOneCoefficientValue = -(7061 / 1000) ∧
              readout.threePZeroCoefficientValue = -(2832 / 1000) ∧
                readout.threePTwoCoefficientValue = -(8056 / 1000) ∧
                  readout.sdMixingCoefficientValue = -(3424 / 1000)

def SourceFormulaAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.SWaveContactFormulasAt ∧
      readout.PWaveContactFormulasAt ∧
        readout.ReciprocalSDMixingFormulasAt ∧
          readout.NineContactChannelCountingAt ∧
            readout.OrderSpecificCalibrationAndCutoffAt ∧
              readout.PrintedNNLOSharpCoefficientsAt

theorem selected_partial_wave_channels_have_exactly_nine_contact_parameters
    (readout : ProjectedContactFormulaReadout)
    (counting : readout.NineContactChannelCountingAt) :
    readout.totalContactParameterCountValue = 9 := by
  rcases counting with ⟨sCount, sCoefficients, pCount, pCoefficients,
    mixingCount, mixingCoefficients, total⟩
  simpa [sCount, sCoefficients, pCount, pCoefficients,
    mixingCount, mixingCoefficients] using total

def originalNNLOSharpContactReadout : ProjectedContactFormulaReadout where
  incomingMomentumValue := 1
  outgoingMomentumValue := 2
  oneSZeroLeadingCoefficientValue := -(4249 / 1000)
  oneSZeroDerivativeCoefficientValue := 11945 / 1000
  threeSOneLeadingCoefficientValue := -(6508 / 1000)
  threeSOneDerivativeCoefficientValue := 11293 / 1000
  onePOneCoefficientValue := -(2045 / 1000)
  threePOneCoefficientValue := -(7061 / 1000)
  threePZeroCoefficientValue := -(2832 / 1000)
  threePTwoCoefficientValue := -(8056 / 1000)
  sdMixingCoefficientValue := -(3424 / 1000)
  oneSZeroPotentialValue := -(4249 / 1000) + 11945 / 1000 * (1 ^ 2 + 2 ^ 2)
  threeSOnePotentialValue := -(6508 / 1000) + 11293 / 1000 * (1 ^ 2 + 2 ^ 2)
  onePOnePotentialValue := -(2045 / 1000) * 1 * 2
  threePOnePotentialValue := -(7061 / 1000) * 1 * 2
  threePZeroPotentialValue := -(2832 / 1000) * 1 * 2
  threePTwoPotentialValue := -(8056 / 1000) * 1 * 2
  dFromSPotentialValue := -(3424 / 1000) * 2 ^ 2
  sFromDPotentialValue := -(3424 / 1000) * 1 ^ 2
  sWaveChannelCountValue := 2
  coefficientsPerSWaveValue := 2
  pWaveChannelCountValue := 4
  coefficientsPerPWaveValue := 1
  mixingChannelCountValue := 1
  coefficientsPerMixingChannelValue := 1
  totalContactParameterCountValue := 9
  nloCalibrationUpperBoundMeV := 50
  nnloCalibrationUpperBoundMeV := 100
  nloSharpCutoffMeV := 500
  nnloSharpCutoffMeV := 875
  nloExponentialCutoffMeV := 600
  nnloExponentialCutoffMeV := 1050

theorem original_nnlo_sharp_contact_formulas_are_nonvacuously_realized :
    originalNNLOSharpContactReadout.SourceFormulaAt := by
  norm_num [SourceFormulaAt, FormulaDomainAt, SWaveContactFormulasAt,
    PWaveContactFormulasAt, ReciprocalSDMixingFormulasAt,
    NineContactChannelCountingAt, OrderSpecificCalibrationAndCutoffAt,
    PrintedNNLOSharpCoefficientsAt, originalNNLOSharpContactReadout]

theorem common_sd_contact_coefficient_need_not_give_equal_transition_values :
    originalNNLOSharpContactReadout.ReciprocalSDMixingFormulasAt ∧
      originalNNLOSharpContactReadout.dFromSPotentialValue ≠
        originalNNLOSharpContactReadout.sFromDPotentialValue := by
  norm_num [ReciprocalSDMixingFormulasAt, originalNNLOSharpContactReadout]

namespace Countermodels

def HasNineNamedContactParametersAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.totalContactParameterCountValue = 9

def HasPrintedProjectedContactFormulasAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.SWaveContactFormulasAt ∧
    readout.PWaveContactFormulasAt ∧
      readout.ReciprocalSDMixingFormulasAt

def nineContactsWithWrongSWavePotential :
    ProjectedContactFormulaReadout :=
  { originalNNLOSharpContactReadout with oneSZeroPotentialValue := 0 }

theorem nine_named_contact_parameters_do_not_supply_projected_channel_formulas :
    HasNineNamedContactParametersAt nineContactsWithWrongSWavePotential ∧
      ¬HasPrintedProjectedContactFormulasAt
        nineContactsWithWrongSWavePotential := by
  norm_num [HasNineNamedContactParametersAt,
    HasPrintedProjectedContactFormulasAt, SWaveContactFormulasAt,
    nineContactsWithWrongSWavePotential, originalNNLOSharpContactReadout]

def correctSPContactsWithWrongSDMixing :
    ProjectedContactFormulaReadout :=
  { originalNNLOSharpContactReadout with dFromSPotentialValue := 0 }

theorem correct_s_and_p_wave_contacts_do_not_supply_sd_mixing :
    correctSPContactsWithWrongSDMixing.SWaveContactFormulasAt ∧
      correctSPContactsWithWrongSDMixing.PWaveContactFormulasAt ∧
        ¬correctSPContactsWithWrongSDMixing.ReciprocalSDMixingFormulasAt := by
  norm_num [SWaveContactFormulasAt, PWaveContactFormulasAt,
    ReciprocalSDMixingFormulasAt, correctSPContactsWithWrongSDMixing,
    originalNNLOSharpContactReadout]

def nineContactsWithWrongChannelDistribution :
    ProjectedContactFormulaReadout :=
  { originalNNLOSharpContactReadout with
    sWaveChannelCountValue := 1
    pWaveChannelCountValue := 6 }

theorem nine_contact_count_does_not_supply_the_four_four_one_channel_split :
    HasNineNamedContactParametersAt nineContactsWithWrongChannelDistribution ∧
      ¬nineContactsWithWrongChannelDistribution.NineContactChannelCountingAt := by
  norm_num [HasNineNamedContactParametersAt, NineContactChannelCountingAt,
    nineContactsWithWrongChannelDistribution, originalNNLOSharpContactReadout]

def wrongNLOFitWindowWithCorrectNNLOWindow :
    ProjectedContactFormulaReadout :=
  { originalNNLOSharpContactReadout with
    nloCalibrationUpperBoundMeV := 100 }

def HasNNLOFitBelowOneHundredMeVAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.nnloCalibrationUpperBoundMeV = 100

def HasNLOFitBelowFiftyMeVAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.nloCalibrationUpperBoundMeV = 50

theorem nnlo_calibration_window_does_not_determine_the_nlo_fit_window :
    HasNNLOFitBelowOneHundredMeVAt
        wrongNLOFitWindowWithCorrectNNLOWindow ∧
      ¬HasNLOFitBelowFiftyMeVAt
        wrongNLOFitWindowWithCorrectNNLOWindow := by
  norm_num [HasNNLOFitBelowOneHundredMeVAt,
    HasNLOFitBelowFiftyMeVAt, wrongNLOFitWindowWithCorrectNNLOWindow,
    originalNNLOSharpContactReadout]

def HasSelectedNNLOSharpCutoffAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.nnloSharpCutoffMeV = 875

def HasIdenticalSharpAndExponentialNNLOCutoffsAt
    (readout : ProjectedContactFormulaReadout) : Prop :=
  readout.nnloSharpCutoffMeV = readout.nnloExponentialCutoffMeV

theorem selected_nnlo_sharp_cutoff_is_not_the_selected_exponential_cutoff :
    HasSelectedNNLOSharpCutoffAt originalNNLOSharpContactReadout ∧
      ¬HasIdenticalSharpAndExponentialNNLOCutoffsAt
        originalNNLOSharpContactReadout := by
  norm_num [HasSelectedNNLOSharpCutoffAt,
    HasIdenticalSharpAndExponentialNNLOCutoffsAt,
    originalNNLOSharpContactReadout]

end Countermodels

end ProjectedContactFormulaReadout

/-- Selected NLO/NNLO and experimental columns of the original deuteron table. -/
structure DeuteronObservableTableReadout where
  nloBindingEnergyMeV : Real
  nnloBindingEnergyMeV : Real
  experimentalBindingEnergyMeV : Real
  nloQuadrupoleMomentFmSquared : Real
  nnloQuadrupoleMomentFmSquared : Real
  experimentalQuadrupoleMomentFmSquared : Real
  nloAsymptoticDSRatio : Real
  nnloAsymptoticDSRatio : Real
  experimentalAsymptoticDSRatio : Real
  nloMatterRadiusFm : Real
  nnloMatterRadiusFm : Real
  experimentalMatterRadiusFm : Real
  nloAsymptoticNormalization : Real
  nnloAsymptoticNormalization : Real
  experimentalAsymptoticNormalization : Real
  nloDStateProbabilityPercent : Real
  nnloDStateProbabilityPercent : Real
  experimentalDStateProbabilityMeasurementCount : Nat
  nloExponentialCutoffMeV : Real
  nnloExponentialCutoffMeV : Real
  selectedNNLOCutoffGeV : Real
  firstSpuriousBindingEnergyGeV : Real
  secondSpuriousBindingEnergyGeV : Real
  lowEnergyPredictionUpperBoundMeV : Real

namespace DeuteronObservableTableReadout

def BindingEnergyRowAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.nloBindingEnergyMeV = -(21650 / 10000) ∧
    readout.nnloBindingEnergyMeV = -(22238 / 10000) ∧
      readout.experimentalBindingEnergyMeV = -(2224575 / 1000000)

def QuadrupoleAndAsymptoticRowsAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.nloQuadrupoleMomentFmSquared = 266 / 1000 ∧
    readout.nnloQuadrupoleMomentFmSquared = 262 / 1000 ∧
      readout.experimentalQuadrupoleMomentFmSquared = 2859 / 10000 ∧
        readout.nloAsymptoticDSRatio = 248 / 10000 ∧
          readout.nnloAsymptoticDSRatio = 245 / 10000 ∧
            readout.experimentalAsymptoticDSRatio = 256 / 10000 ∧
              readout.nloMatterRadiusFm = 1975 / 1000 ∧
                readout.nnloMatterRadiusFm = 1967 / 1000 ∧
                  readout.experimentalMatterRadiusFm = 19671 / 10000 ∧
                    readout.nloAsymptoticNormalization = 866 / 1000 ∧
                      readout.nnloAsymptoticNormalization = 884 / 1000 ∧
                        readout.experimentalAsymptoticNormalization =
                          8846 / 10000

def DStateProbabilityClassificationAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.nloDStateProbabilityPercent = 362 / 100 ∧
    readout.nnloDStateProbabilityPercent = 611 / 100 ∧
      readout.experimentalDStateProbabilityMeasurementCount = 0

def SelectedExponentialCutoffsAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.nloExponentialCutoffMeV = 600 ∧
    readout.nnloExponentialCutoffMeV = 1050 ∧
      readout.selectedNNLOCutoffGeV = 105 / 100

def SpuriousStateScalesAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.firstSpuriousBindingEnergyGeV = 471 / 10 ∧
    readout.secondSpuriousBindingEnergyGeV = 5 / 2 ∧
      readout.lowEnergyPredictionUpperBoundMeV = 350

def SourceTableAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.BindingEnergyRowAt ∧
    readout.QuadrupoleAndAsymptoticRowsAt ∧
      readout.DStateProbabilityClassificationAt ∧
        readout.SelectedExponentialCutoffsAt ∧
          readout.SpuriousStateScalesAt

theorem nnlo_binding_improves_without_becoming_exact
    (readout : DeuteronObservableTableReadout)
    (binding : readout.BindingEnergyRowAt) :
    |readout.nnloBindingEnergyMeV - readout.experimentalBindingEnergyMeV| <
        |readout.nloBindingEnergyMeV - readout.experimentalBindingEnergyMeV| ∧
      readout.nnloBindingEnergyMeV ≠ readout.experimentalBindingEnergyMeV := by
  rcases binding with ⟨nlo, nnlo, experiment⟩
  rw [nlo, nnlo, experiment]
  norm_num

theorem reported_deep_states_lie_above_the_selected_nnlo_cutoff
    (readout : DeuteronObservableTableReadout)
    (cutoffs : readout.SelectedExponentialCutoffsAt)
    (states : readout.SpuriousStateScalesAt) :
    readout.selectedNNLOCutoffGeV < readout.firstSpuriousBindingEnergyGeV ∧
      readout.selectedNNLOCutoffGeV <
        readout.secondSpuriousBindingEnergyGeV := by
  rcases cutoffs with ⟨_, _, cutoff⟩
  rcases states with ⟨first, second, _⟩
  rw [cutoff, first, second]
  norm_num

def originalExponentialDeuteronReadout : DeuteronObservableTableReadout where
  nloBindingEnergyMeV := -(21650 / 10000)
  nnloBindingEnergyMeV := -(22238 / 10000)
  experimentalBindingEnergyMeV := -(2224575 / 1000000)
  nloQuadrupoleMomentFmSquared := 266 / 1000
  nnloQuadrupoleMomentFmSquared := 262 / 1000
  experimentalQuadrupoleMomentFmSquared := 2859 / 10000
  nloAsymptoticDSRatio := 248 / 10000
  nnloAsymptoticDSRatio := 245 / 10000
  experimentalAsymptoticDSRatio := 256 / 10000
  nloMatterRadiusFm := 1975 / 1000
  nnloMatterRadiusFm := 1967 / 1000
  experimentalMatterRadiusFm := 19671 / 10000
  nloAsymptoticNormalization := 866 / 1000
  nnloAsymptoticNormalization := 884 / 1000
  experimentalAsymptoticNormalization := 8846 / 10000
  nloDStateProbabilityPercent := 362 / 100
  nnloDStateProbabilityPercent := 611 / 100
  experimentalDStateProbabilityMeasurementCount := 0
  nloExponentialCutoffMeV := 600
  nnloExponentialCutoffMeV := 1050
  selectedNNLOCutoffGeV := 105 / 100
  firstSpuriousBindingEnergyGeV := 471 / 10
  secondSpuriousBindingEnergyGeV := 5 / 2
  lowEnergyPredictionUpperBoundMeV := 350

theorem original_deuteron_table_is_nonvacuously_realized :
    originalExponentialDeuteronReadout.SourceTableAt := by
  norm_num [SourceTableAt, BindingEnergyRowAt,
    QuadrupoleAndAsymptoticRowsAt, DStateProbabilityClassificationAt,
    SelectedExponentialCutoffsAt, SpuriousStateScalesAt,
    originalExponentialDeuteronReadout]

namespace Countermodels

def HasNegativeNNLOBindingEnergyAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.nnloBindingEnergyMeV < 0

def HasExactExperimentalBindingEnergyAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  readout.nnloBindingEnergyMeV = readout.experimentalBindingEnergyMeV

theorem negative_nnlo_deuteron_binding_is_not_exact_experimental_agreement :
    HasNegativeNNLOBindingEnergyAt originalExponentialDeuteronReadout ∧
      ¬HasExactExperimentalBindingEnergyAt
        originalExponentialDeuteronReadout := by
  norm_num [HasNegativeNNLOBindingEnergyAt,
    HasExactExperimentalBindingEnergyAt, originalExponentialDeuteronReadout]

def HasReportedDStateProbabilityAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  0 < readout.nnloDStateProbabilityPercent

def HasMeasuredDStateProbabilityAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  0 < readout.experimentalDStateProbabilityMeasurementCount

theorem reported_d_state_probability_is_not_an_experimental_observable :
    HasReportedDStateProbabilityAt originalExponentialDeuteronReadout ∧
      ¬HasMeasuredDStateProbabilityAt
        originalExponentialDeuteronReadout := by
  norm_num [HasReportedDStateProbabilityAt,
    HasMeasuredDStateProbabilityAt, originalExponentialDeuteronReadout]

def HasImprovedNNLOBindingEnergyAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  |readout.nnloBindingEnergyMeV - readout.experimentalBindingEnergyMeV| <
    |readout.nloBindingEnergyMeV - readout.experimentalBindingEnergyMeV|

def HasImprovedNNLOQuadrupoleMomentAt
    (readout : DeuteronObservableTableReadout) : Prop :=
  |readout.nnloQuadrupoleMomentFmSquared -
      readout.experimentalQuadrupoleMomentFmSquared| <
    |readout.nloQuadrupoleMomentFmSquared -
      readout.experimentalQuadrupoleMomentFmSquared|

theorem improved_deuteron_binding_does_not_imply_improved_quadrupole_moment :
    HasImprovedNNLOBindingEnergyAt originalExponentialDeuteronReadout ∧
      ¬HasImprovedNNLOQuadrupoleMomentAt
        originalExponentialDeuteronReadout := by
  norm_num [HasImprovedNNLOBindingEnergyAt,
    HasImprovedNNLOQuadrupoleMomentAt, originalExponentialDeuteronReadout]

end Countermodels

end DeuteronObservableTableReadout

/--
Paper-local value readout for the original regulator and
Lippmann-Schwinger formula chain. Radial integration, orbital summation,
partial-wave projection, and numerical solution remain selected imported
operations; Lean retains their printed composition and normalization without
pretending to perform them.
-/
structure RegulatedLippmannSchwingerFormulaReadout where
  cutoffValue : Real
  exponentialPowerValue : Nat
  etaValue : Real
  nucleonMassValue : Real
  boundStateEnergyValue : Real
  stepFunctionValueAt : Real -> Real
  regulatorValueAt : Regulator -> Real -> Real
  unregulatedPotentialValueAt : Real -> Real -> Complex
  regulatedPotentialValueAt : Regulator -> Real -> Real -> Complex
  partialWavePotentialValueAt :
    Nat -> Nat -> Nat -> Nat -> Real -> Real -> Complex
  partialWaveTMatrixValueAt :
    Nat -> Nat -> Nat -> Nat -> Real -> Real -> Complex
  orbitalSumValue : (Nat -> Complex) -> Complex
  positiveRadialIntegralValue : (Real -> Complex) -> Complex
  boundStateOrbitalSet : Finset Nat
  boundStateWaveFunctionValueAt : Nat -> Real -> Complex

namespace RegulatedLippmannSchwingerFormulaReadout

/-- Positive cutoff, positive eta, and positive nucleon mass. The admissible
exponential family and the paper's selected n = 2 member are kept separately
below. -/
def FormulaDomainAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  0 < readout.cutoffValue /\
    0 < readout.etaValue /\
      0 < readout.nucleonMassValue

/-- Author TeX lines 532-539: the regulator family permits n = 2, 3, ...,
the paper then works throughout with n = 2, and n = 1 is excluded at the
retained order. -/
def ExponentialPowerChoiceAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  2 <= readout.exponentialPowerValue /\
    readout.exponentialPowerValue = 2

/-- The imported step function has the source-used values away from its
unspecified boundary. -/
def StepFunctionAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  (forall x, x < 0 -> readout.stepFunctionValueAt x = 0) /\
    (forall x, 0 < x -> readout.stepFunctionValueAt x = 1)

/--
Author TeX lines 522-526, equation (Vreg): the regulated potential is the
unregulated potential multiplied by one regulator factor at each external
momentum.
-/
def EquationVregAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  forall regulator incomingMomentum outgoingMomentum,
    readout.regulatedPotentialValueAt
        regulator incomingMomentum outgoingMomentum =
      (readout.regulatorValueAt regulator incomingMomentum : Complex) *
        readout.unregulatedPotentialValueAt
          incomingMomentum outgoingMomentum *
          (readout.regulatorValueAt regulator outgoingMomentum : Complex)

/-- Author TeX line 529, equation (reg1): sharp cutoff. -/
def EquationRegOneAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  forall momentum,
    readout.regulatorValueAt .sharp momentum =
      readout.stepFunctionValueAt
        (readout.cutoffValue ^ 2 - momentum ^ 2)

/-- Author TeX line 530, equation (reg2): exponential cutoff. -/
def EquationRegTwoAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  forall momentum,
    readout.regulatorValueAt .exponential momentum =
      Real.exp
        (-(momentum ^ (2 * readout.exponentialPowerValue) /
          readout.cutoffValue ^ (2 * readout.exponentialPowerValue)))

def RegularizationSourceFormulaAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.ExponentialPowerChoiceAt /\
      readout.StepFunctionAt /\
        readout.EquationVregAt /\
          readout.EquationRegOneAt /\
            readout.EquationRegTwoAt

/--
The source kernel inside the projected scattering LS equation, retaining the
p-double-prime squared radial measure, (2 pi)^(-3), potential, resolvent
denominator, and T-matrix factor.
-/
def ScatteringKernelAt
    (readout : RegulatedLippmannSchwingerFormulaReadout)
    (spin totalAngularMomentum outgoingOrbital incomingOrbital
      intermediateOrbital : Nat)
    (outgoingMomentum incomingMomentum intermediateMomentum : Real) :
    Complex :=
  (((intermediateMomentum ^ 2 /
      (2 * Real.pi) ^ 3 : Real) : Complex) *
      readout.partialWavePotentialValueAt
        spin totalAngularMomentum outgoingOrbital intermediateOrbital
          outgoingMomentum intermediateMomentum) *
    (1 /
      (((incomingMomentum ^ 2 - intermediateMomentum ^ 2 : Real) : Complex) -
        Complex.I * (readout.etaValue : Complex))) *
      readout.partialWaveTMatrixValueAt
        spin totalAngularMomentum intermediateOrbital incomingOrbital
          intermediateMomentum incomingMomentum

/--
Author TeX lines 562-568, equation (LSeq): the projected scattering T matrix
is V plus the orbital sum of the positive-radial integral of V G_0 T.
-/
def EquationLSeqAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  forall spin totalAngularMomentum outgoingOrbital incomingOrbital
      outgoingMomentum incomingMomentum,
    readout.partialWaveTMatrixValueAt
        spin totalAngularMomentum outgoingOrbital incomingOrbital
          outgoingMomentum incomingMomentum =
      readout.partialWavePotentialValueAt
          spin totalAngularMomentum outgoingOrbital incomingOrbital
            outgoingMomentum incomingMomentum +
        readout.orbitalSumValue
          (fun intermediateOrbital =>
            readout.positiveRadialIntegralValue
              (fun intermediateMomentum =>
                readout.ScatteringKernelAt spin totalAngularMomentum
                  outgoingOrbital incomingOrbital intermediateOrbital
                    outgoingMomentum incomingMomentum intermediateMomentum))

/-- Author TeX lines 668-673: the deuteron bound-state equation uses s = j = 1
and only l = 0, 2. -/
def BoundStateChannelAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  readout.boundStateOrbitalSet = {0, 2}

/-- Source kernel inside the homogeneous bound-state equation. -/
def BoundStateKernelAt
    (readout : RegulatedLippmannSchwingerFormulaReadout)
    (orbital intermediateOrbital : Nat)
    (momentum intermediateMomentum : Real) : Complex :=
  (((intermediateMomentum ^ 2 /
      (2 * Real.pi) ^ 3 : Real) : Complex) *
      readout.partialWavePotentialValueAt
        1 1 orbital intermediateOrbital momentum intermediateMomentum) *
    readout.boundStateWaveFunctionValueAt
      intermediateOrbital intermediateMomentum

/--
Author TeX lines 668-673, equation (LSb): homogeneous deuteron equation with
the printed energy denominator and the selected S-D orbital sum.
-/
def EquationLSbAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  forall orbital,
    orbital ∈ readout.boundStateOrbitalSet ->
      forall momentum,
        readout.boundStateWaveFunctionValueAt orbital momentum =
          (1 /
            ((readout.boundStateEnergyValue -
              momentum ^ 2 / readout.nucleonMassValue : Real) : Complex)) *
            Finset.sum readout.boundStateOrbitalSet
              (fun intermediateOrbital =>
                readout.positiveRadialIntegralValue
                  (fun intermediateMomentum =>
                    readout.BoundStateKernelAt orbital intermediateOrbital
                      momentum intermediateMomentum))

def LippmannSchwingerSourceFormulaAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationLSeqAt /\
      readout.BoundStateChannelAt /\
        readout.EquationLSbAt

def SourceFormulaAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  readout.RegularizationSourceFormulaAt /\
    readout.LippmannSchwingerSourceFormulaAt

theorem bound_state_channel_has_two_orbitals
    (readout : RegulatedLippmannSchwingerFormulaReadout)
    (channel : readout.BoundStateChannelAt) :
    readout.boundStateOrbitalSet.card = 2 := by
  rw [channel]
  decide

theorem selected_exponential_power_excludes_one
    (readout : RegulatedLippmannSchwingerFormulaReadout)
    (choice : readout.ExponentialPowerChoiceAt) :
    readout.exponentialPowerValue ≠ 1 := by
  unfold ExponentialPowerChoiceAt at choice
  omega

namespace Countermodels

noncomputable def wrongNamedRegulatedLippmannSchwingerFormulaReadout :
    RegulatedLippmannSchwingerFormulaReadout where
  cutoffValue := 1
  exponentialPowerValue := 2
  etaValue := 1
  nucleonMassValue := 1
  boundStateEnergyValue := -1
  stepFunctionValueAt := fun _ => 0
  regulatorValueAt := fun _ _ => 1
  unregulatedPotentialValueAt := fun _ _ => 0
  regulatedPotentialValueAt := fun _ _ _ => 1
  partialWavePotentialValueAt := fun _ _ _ _ _ _ => 0
  partialWaveTMatrixValueAt := fun _ _ _ _ _ _ => 0
  orbitalSumValue := fun _ => 0
  positiveRadialIntegralValue := fun _ => 0
  boundStateOrbitalSet := ∅
  boundStateWaveFunctionValueAt := fun _ _ => 0

def NamedRegulatedLippmannSchwingerOutputAt
    (readout : RegulatedLippmannSchwingerFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.ExponentialPowerChoiceAt /\
      readout.boundStateEnergyValue < 0

theorem named_regulated_Lippmann_Schwinger_output_does_not_supply_printed_formulas :
    NamedRegulatedLippmannSchwingerOutputAt
        wrongNamedRegulatedLippmannSchwingerFormulaReadout /\
      Not wrongNamedRegulatedLippmannSchwingerFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedRegulatedLippmannSchwingerOutputAt, FormulaDomainAt,
      ExponentialPowerChoiceAt,
      wrongNamedRegulatedLippmannSchwingerFormulaReadout]
  · intro formulas
    have regularized := formulas.1.2.2.2.1 .sharp 0 0
    norm_num [EquationVregAt,
      wrongNamedRegulatedLippmannSchwingerFormulaReadout] at regularized

end Countermodels

end RegulatedLippmannSchwingerFormulaReadout

/--
Paper-local semantic vocabulary. The fields select physical data and
proposition-valued relations; no field carries a proof of a desired result.
-/
structure ChiralTwoNucleonFramework (Value : Type u) where
  powerCounting :
    EffectiveTheory.PowerCountingContext Contribution Order Regime
  potentialAt : Order → Potential
  reportedValue : Target → Value
  selectedFullDynamics : FullDynamics
  cutoffValue : Real
  exponentialPowerValue : Nat
  etaValue : Real
  nucleonMassValue : Real
  boundStateEnergyValue : Real
  stepFunctionValueAt : Real -> Real
  regulatorValueAt : Regulator -> Real -> Real
  unregulatedPotentialValueAt : Real -> Real -> Complex
  regulatedPotentialValueAt : Regulator -> Real -> Real -> Complex
  partialWavePotentialValueAt :
    Nat -> Nat -> Nat -> Nat -> Real -> Real -> Complex
  partialWaveTMatrixValueAt :
    Nat -> Nat -> Nat -> Nat -> Real -> Real -> Complex
  orbitalSumValue : (Nat -> Complex) -> Complex
  positiveRadialIntegralValue : (Real -> Complex) -> Complex
  boundStateOrbitalSet : Finset Nat
  boundStateWaveFunctionValueAt : Nat -> Real -> Complex
  regulatedLippmannSchwingerFormulaReadout :
    RegulatedLippmannSchwingerFormulaReadout
  projectedContactFormulaReadout : ProjectedContactFormulaReadout
  deuteronObservableTableReadout : DeuteronObservableTableReadout
  contactCoefficientValueAt : Channel -> Nat -> Real
  projectedContactPotentialValueAt : Channel -> Real -> Real -> Real
  dFromSMixingPotentialValueAt : Real -> Real -> Real
  sFromDMixingPotentialValueAt : Real -> Real -> Real
  calibrationUpperBoundMeVAt : Order -> Real
  selectedCutoffMeVAt : Order -> Regulator -> Real

  potentialImportedFromPartI : Potential → Prop
  potentialRenormalizedThrough : Potential → Order → Prop
  potentialContains : Potential → Contribution → Prop
  potentialConstructedPerturbativelyThrough :
    Potential → Regime → Order → Prop

  regulatorCompatibleWithSymmetries : Regulator → Prop
  potentialRegularizedByAt :
    Potential → Regulator → Regime → Prop
  regulatorModificationBeyondOrder :
    Regulator → Order → Prop
  cutoffWindowAdmissibleAt :
    Potential → Regime → Prop
  potentialValidAt : Potential → Regime → Prop

  fullDynamicsPerturbativeAt : FullDynamics → Regime → Prop
  potentialIterationRequiredForAt :
    Potential → FullDynamics → Regime → Prop
  fullDynamicsGeneratedByIterationOf :
    Potential → FullDynamics → Regime → Prop
  scatteringEquationSolvedWith :
    Potential → Regulator → Regime → Prop
  boundStateEquationSolvedWith :
    Potential → Regulator → Regime → Prop

  numberOfContactParameters : Nat
  calibrationUsesChannel : Calibration → Channel → Prop
  calibrationFixesContactsAt :
    Calibration → Potential → Regime → Prop
  calibrationAgreementAt :
    Calibration → Potential → Regime → Prop
  fitImprovesFromToAt :
    Potential → Potential → Regime → Prop

  targetExcludedFromCalibration :
    Calibration → Target → Prop
  targetRequiresAdditionalContactThrough :
    Target → Order → Prop
  targetCalculatedAfterCalibrationAt :
    Potential → Calibration → Target → Regime → Value → Prop
  targetAgreesWithComparisonAt :
    Target → Value → Regime → Prop
  predictionStableAcrossFitProceduresAt :
    Target → Regime → Prop

  deuteronBindingUsedInCalibration : Calibration → Prop
  dStateProbabilityObservable : Unit → Prop
  spuriousDeepStatesAppearFor : Potential → Prop
  spuriousDeepStatesInsideRegime : Potential → Regime → Prop
  spuriousDeepStatesAffectLowEnergyObservables : Potential → Prop

  deltaExtensionCompleteAt : Potential → Order → Prop
  deltaPotentialIteratedAt : Potential → Regime → Prop
  deltaQuantitativeConclusionEstablished : Unit → Prop
  higherOrderContactsExpectedToRepair :
    Channel → Prop

namespace ChiralTwoNucleonFramework

variable {Value : Type u}

/-- Every projected source coefficient and value is tied to its selected channel. -/
def ProjectedContactFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  let readout := framework.projectedContactFormulaReadout
  let p := readout.incomingMomentumValue
  let p' := readout.outgoingMomentumValue
  readout.oneSZeroLeadingCoefficientValue =
      framework.contactCoefficientValueAt .oneSZero 0 ∧
    readout.oneSZeroDerivativeCoefficientValue =
        framework.contactCoefficientValueAt .oneSZero 1 ∧
      readout.threeSOneLeadingCoefficientValue =
          framework.contactCoefficientValueAt .threeSOne 0 ∧
        readout.threeSOneDerivativeCoefficientValue =
            framework.contactCoefficientValueAt .threeSOne 1 ∧
          readout.onePOneCoefficientValue =
              framework.contactCoefficientValueAt .onePOne 0 ∧
            readout.threePOneCoefficientValue =
                framework.contactCoefficientValueAt .threePOne 0 ∧
              readout.threePZeroCoefficientValue =
                  framework.contactCoefficientValueAt .threePZero 0 ∧
                readout.threePTwoCoefficientValue =
                    framework.contactCoefficientValueAt .threePTwo 0 ∧
                  readout.sdMixingCoefficientValue =
                      framework.contactCoefficientValueAt .epsilonOne 0 ∧
                    readout.oneSZeroPotentialValue =
                        framework.projectedContactPotentialValueAt
                          .oneSZero p p' ∧
                      readout.threeSOnePotentialValue =
                          framework.projectedContactPotentialValueAt
                            .threeSOne p p' ∧
                        readout.onePOnePotentialValue =
                            framework.projectedContactPotentialValueAt
                              .onePOne p p' ∧
                          readout.threePOnePotentialValue =
                              framework.projectedContactPotentialValueAt
                                .threePOne p p' ∧
                            readout.threePZeroPotentialValue =
                                framework.projectedContactPotentialValueAt
                                  .threePZero p p' ∧
                              readout.threePTwoPotentialValue =
                                  framework.projectedContactPotentialValueAt
                                    .threePTwo p p' ∧
                                readout.dFromSPotentialValue =
                                    framework.dFromSMixingPotentialValueAt
                                      p p' ∧
                                  readout.sFromDPotentialValue =
                                      framework.sFromDMixingPotentialValueAt
                                        p p' ∧
                                    readout.totalContactParameterCountValue =
                                        framework.numberOfContactParameters ∧
                                      readout.nloCalibrationUpperBoundMeV =
                                          framework.calibrationUpperBoundMeVAt
                                            .nextToLeading ∧
                                        readout.nnloCalibrationUpperBoundMeV =
                                            framework.calibrationUpperBoundMeVAt
                                              .nextToNextToLeading ∧
                                          readout.nloSharpCutoffMeV =
                                              framework.selectedCutoffMeVAt
                                                .nextToLeading .sharp ∧
                                            readout.nnloSharpCutoffMeV =
                                                framework.selectedCutoffMeVAt
                                                  .nextToNextToLeading .sharp ∧
                                              readout.nloExponentialCutoffMeV =
                                                  framework.selectedCutoffMeVAt
                                                    .nextToLeading .exponential ∧
                                                readout.nnloExponentialCutoffMeV =
                                                  framework.selectedCutoffMeVAt
                                                    .nextToNextToLeading .exponential

def SelectedProjectedContactFormulaAt
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.ProjectedContactFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.projectedContactFormulaReadout.SourceFormulaAt

def DeuteronObservableTableRepresentsSelectedPhysicsAt
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  let readout := framework.deuteronObservableTableReadout
  readout.nnloBindingEnergyMeV = framework.boundStateEnergyValue ∧
    readout.nloExponentialCutoffMeV =
        framework.selectedCutoffMeVAt .nextToLeading .exponential ∧
      readout.nnloExponentialCutoffMeV =
          framework.selectedCutoffMeVAt .nextToNextToLeading .exponential ∧
        readout.selectedNNLOCutoffGeV * 1000 =
          framework.selectedCutoffMeVAt .nextToNextToLeading .exponential

def SelectedDeuteronObservableTableAt
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.DeuteronObservableTableRepresentsSelectedPhysicsAt ∧
    framework.deuteronObservableTableReadout.SourceTableAt

/--
The printed regulator and LS readout is tied to the exact selected numeric
and functional data owned by this paper-local context.
-/
def RegulatedLippmannSchwingerFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  let readout := framework.regulatedLippmannSchwingerFormulaReadout
  readout.cutoffValue = framework.cutoffValue /\
    readout.exponentialPowerValue = framework.exponentialPowerValue /\
      readout.etaValue = framework.etaValue /\
        readout.nucleonMassValue = framework.nucleonMassValue /\
          readout.boundStateEnergyValue = framework.boundStateEnergyValue /\
            readout.stepFunctionValueAt = framework.stepFunctionValueAt /\
              readout.regulatorValueAt = framework.regulatorValueAt /\
                readout.unregulatedPotentialValueAt =
                    framework.unregulatedPotentialValueAt /\
                  readout.regulatedPotentialValueAt =
                      framework.regulatedPotentialValueAt /\
                    readout.partialWavePotentialValueAt =
                        framework.partialWavePotentialValueAt /\
                      readout.partialWaveTMatrixValueAt =
                          framework.partialWaveTMatrixValueAt /\
                        readout.orbitalSumValue = framework.orbitalSumValue /\
                          readout.positiveRadialIntegralValue =
                              framework.positiveRadialIntegralValue /\
                            readout.boundStateOrbitalSet =
                                framework.boundStateOrbitalSet /\
                              readout.boundStateWaveFunctionValueAt =
                                framework.boundStateWaveFunctionValueAt

def SelectedRegulatorFormulaPackageAt
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.RegulatedLippmannSchwingerFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.regulatedLippmannSchwingerFormulaReadout.RegularizationSourceFormulaAt

def SelectedLippmannSchwingerFormulaPackageAt
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.RegulatedLippmannSchwingerFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.regulatedLippmannSchwingerFormulaReadout.LippmannSchwingerSourceFormulaAt

/--
Introduction and Sec. 2: one-pion exchange contributes at LO, while the
two-derivative contact interactions first contribute at NLO.
-/
def SelectedPowerCountingComparison
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.powerCounting.StrictContributionComparisonAt
    .onePionExchange .derivativeContact
      .leading .nextToLeading .elasticPrediction

def PotentialInputSetup
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.potentialAt .leading = .leading ∧
    framework.potentialAt .nextToLeading = .nextToLeading ∧
      framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading ∧
        framework.potentialImportedFromPartI
          (framework.potentialAt .nextToLeading) ∧
          framework.SelectedPowerCountingComparison

/--
Imported Part-I construction plus the paper's renormalization calculation.
-/
def FiniteOrderPotentialCalculation
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.PotentialInputSetup →
    framework.powerCounting.NonvacuousSoundAt .elasticPrediction ∧
      framework.powerCounting.CompleteThrough
        .elasticPrediction .nextToNextToLeading ∧
      framework.potentialRenormalizedThrough
        (framework.potentialAt .nextToNextToLeading)
        .nextToNextToLeading ∧
      framework.potentialConstructedPerturbativelyThrough
        (framework.potentialAt .nextToNextToLeading)
        .elasticPrediction .nextToNextToLeading ∧
      framework.potentialContains
        (framework.potentialAt .nextToNextToLeading)
        .onePionExchange ∧
      framework.potentialContains
        (framework.potentialAt .nextToNextToLeading)
        .leadingTwoPionExchange ∧
      framework.potentialContains
        (framework.potentialAt .nextToNextToLeading)
        .subleadingTwoPionExchange ∧
      framework.potentialContains
        (framework.potentialAt .nextToNextToLeading)
        .leadingContact ∧
      framework.potentialContains
        (framework.potentialAt .nextToNextToLeading)
        .derivativeContact

def FiniteOrderPotentialResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.powerCounting.NonvacuousSoundAt .elasticPrediction ∧
    framework.powerCounting.CompleteThrough
      .elasticPrediction .nextToNextToLeading ∧
    framework.potentialRenormalizedThrough
      (framework.potentialAt .nextToNextToLeading)
      .nextToNextToLeading ∧
    framework.potentialConstructedPerturbativelyThrough
      (framework.potentialAt .nextToNextToLeading)
      .elasticPrediction .nextToNextToLeading ∧
    framework.potentialContains
      (framework.potentialAt .nextToNextToLeading)
      .onePionExchange ∧
    framework.potentialContains
      (framework.potentialAt .nextToNextToLeading)
      .leadingTwoPionExchange ∧
    framework.potentialContains
      (framework.potentialAt .nextToNextToLeading)
      .subleadingTwoPionExchange ∧
    framework.potentialContains
      (framework.potentialAt .nextToNextToLeading)
      .leadingContact ∧
    framework.potentialContains
      (framework.potentialAt .nextToNextToLeading)
      .derivativeContact

def RegulatorSetup
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.FiniteOrderPotentialResult ∧
    framework.regulatorCompatibleWithSymmetries .sharp ∧
      framework.regulatorCompatibleWithSymmetries .exponential

def RegulatorCalculation
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.RegulatorSetup →
    framework.potentialRegularizedByAt
        (framework.potentialAt .nextToNextToLeading)
        .sharp .elasticPrediction ∧
      framework.potentialRegularizedByAt
        (framework.potentialAt .nextToNextToLeading)
        .exponential .elasticPrediction ∧
      framework.regulatorModificationBeyondOrder
        .exponential .nextToNextToLeading ∧
      framework.cutoffWindowAdmissibleAt
        (framework.potentialAt .nextToNextToLeading)
        .elasticPrediction ∧
      framework.potentialValidAt
        (framework.potentialAt .nextToNextToLeading)
        .elasticPrediction ∧
      ¬framework.potentialValidAt
        (framework.potentialAt .nextToNextToLeading)
        .shortDistanceOutsideEFT /\
      framework.SelectedRegulatorFormulaPackageAt

def RegulatedPotentialResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.potentialRegularizedByAt
      (framework.potentialAt .nextToNextToLeading)
      .sharp .elasticPrediction ∧
    framework.potentialRegularizedByAt
      (framework.potentialAt .nextToNextToLeading)
      .exponential .elasticPrediction ∧
    framework.regulatorModificationBeyondOrder
      .exponential .nextToNextToLeading ∧
    framework.cutoffWindowAdmissibleAt
      (framework.potentialAt .nextToNextToLeading)
      .elasticPrediction ∧
    framework.potentialValidAt
      (framework.potentialAt .nextToNextToLeading)
      .elasticPrediction ∧
    ¬framework.potentialValidAt
      (framework.potentialAt .nextToNextToLeading)
      .shortDistanceOutsideEFT /\
    framework.SelectedRegulatorFormulaPackageAt

def IteratedDynamicsSetup
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.FiniteOrderPotentialResult ∧
    framework.RegulatedPotentialResult

def LippmannSchwingerCalculation
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.IteratedDynamicsSetup →
    ¬framework.fullDynamicsPerturbativeAt
        framework.selectedFullDynamics .elasticPrediction ∧
      framework.potentialIterationRequiredForAt
        (framework.potentialAt .nextToNextToLeading)
        framework.selectedFullDynamics .elasticPrediction ∧
      framework.fullDynamicsGeneratedByIterationOf
        (framework.potentialAt .nextToNextToLeading)
        framework.selectedFullDynamics
        .elasticPrediction ∧
      framework.scatteringEquationSolvedWith
        (framework.potentialAt .nextToNextToLeading)
        .sharp .elasticPrediction ∧
      framework.boundStateEquationSolvedWith
        (framework.potentialAt .nextToNextToLeading)
        .exponential .elasticPrediction /\
      framework.SelectedLippmannSchwingerFormulaPackageAt

/-!
Part II imports and renormalizes the finite-order potential, regulates it,
and solves the Lippmann-Schwinger equations for scattering and bound-state
dynamics. Calibration, uncalibrated predictions, deuteron assessment, and the
incomplete Delta extension are downstream of this derivation relation.
-/
def EGM1999EffectiveInteractionDerivationObtains
    (framework : ChiralTwoNucleonFramework Value) :
    EGM1999EffectiveInteractionDerivation → Prop
  | .renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution =>
      framework.PotentialInputSetup ∧
        framework.FiniteOrderPotentialCalculation ∧
          framework.regulatorCompatibleWithSymmetries .sharp ∧
            framework.regulatorCompatibleWithSymmetries .exponential ∧
              framework.RegulatorCalculation ∧
                framework.LippmannSchwingerCalculation

def IteratedDynamicsResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.IteratedDynamicsSetup ∧
    ¬framework.fullDynamicsPerturbativeAt
      framework.selectedFullDynamics .elasticPrediction ∧
    framework.potentialIterationRequiredForAt
      (framework.potentialAt .nextToNextToLeading)
      framework.selectedFullDynamics .elasticPrediction ∧
    framework.fullDynamicsGeneratedByIterationOf
      (framework.potentialAt .nextToNextToLeading)
      framework.selectedFullDynamics
      .elasticPrediction ∧
    framework.scatteringEquationSolvedWith
      (framework.potentialAt .nextToNextToLeading)
      .sharp .elasticPrediction ∧
    framework.boundStateEquationSolvedWith
      (framework.potentialAt .nextToNextToLeading)
      .exponential .elasticPrediction /\
    framework.SelectedLippmannSchwingerFormulaPackageAt

def LowPartialWaveCalibrationSetup
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.IteratedDynamicsResult

def LowPartialWaveFitCalculation
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.LowPartialWaveCalibrationSetup →
    (framework.numberOfContactParameters = 9 ∧
      framework.SelectedProjectedContactFormulaAt) ∧
      framework.calibrationUsesChannel
        .lowPartialWaveFit .oneSZero ∧
      framework.calibrationUsesChannel
        .lowPartialWaveFit .threeSOne ∧
      framework.calibrationUsesChannel
        .lowPartialWaveFit .onePOne ∧
      framework.calibrationUsesChannel
        .lowPartialWaveFit .threePZero ∧
      framework.calibrationUsesChannel
        .lowPartialWaveFit .threePOne ∧
      framework.calibrationUsesChannel
        .lowPartialWaveFit .threePTwo ∧
      framework.calibrationUsesChannel
        .lowPartialWaveFit .epsilonOne ∧
      framework.calibrationFixesContactsAt
        .lowPartialWaveFit
        (framework.potentialAt .nextToNextToLeading)
        .lowEnergyCalibration ∧
      framework.calibrationAgreementAt
        .lowPartialWaveFit
        (framework.potentialAt .nextToNextToLeading)
        .lowEnergyCalibration ∧
      framework.fitImprovesFromToAt
        (framework.potentialAt .nextToLeading)
        (framework.potentialAt .nextToNextToLeading)
        .lowEnergyCalibration

def LowPartialWaveCalibrationResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  (framework.numberOfContactParameters = 9 ∧
    framework.SelectedProjectedContactFormulaAt) ∧
    framework.calibrationUsesChannel
      .lowPartialWaveFit .oneSZero ∧
    framework.calibrationUsesChannel
      .lowPartialWaveFit .threeSOne ∧
    framework.calibrationUsesChannel
      .lowPartialWaveFit .onePOne ∧
    framework.calibrationUsesChannel
      .lowPartialWaveFit .threePZero ∧
    framework.calibrationUsesChannel
      .lowPartialWaveFit .threePOne ∧
    framework.calibrationUsesChannel
      .lowPartialWaveFit .threePTwo ∧
    framework.calibrationUsesChannel
      .lowPartialWaveFit .epsilonOne ∧
    framework.calibrationFixesContactsAt
      .lowPartialWaveFit
      (framework.potentialAt .nextToNextToLeading)
      .lowEnergyCalibration ∧
    framework.calibrationAgreementAt
      .lowPartialWaveFit
      (framework.potentialAt .nextToNextToLeading)
      .lowEnergyCalibration ∧
    framework.fitImprovesFromToAt
      (framework.potentialAt .nextToLeading)
      (framework.potentialAt .nextToNextToLeading)
      .lowEnergyCalibration

def SelectedUncalibratedTarget : Target :=
  .phaseShift .threeDOne

/--
Inherited dynamical and calibration basis for the selected prediction. The
three-D-one fit exclusion and no-contact-through-NNLO classification remain
separate paper-local premises rather than being hidden inside this setup.
-/
def UncalibratedPredictionSetup
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.IteratedDynamicsResult ∧
    framework.LowPartialWaveCalibrationResult

def UncalibratedPartialWaveCalculation
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.UncalibratedPredictionSetup →
    framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget →
      ¬framework.targetRequiresAdditionalContactThrough
          SelectedUncalibratedTarget .nextToNextToLeading →
        framework.targetCalculatedAfterCalibrationAt
            (framework.potentialAt .nextToNextToLeading)
            .lowPartialWaveFit SelectedUncalibratedTarget
            .elasticPrediction
            (framework.reportedValue SelectedUncalibratedTarget) ∧
          framework.targetAgreesWithComparisonAt
            SelectedUncalibratedTarget
            (framework.reportedValue SelectedUncalibratedTarget)
            .elasticPrediction ∧
          framework.predictionStableAcrossFitProceduresAt
            SelectedUncalibratedTarget .elasticPrediction

def UncalibratedPredictionResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.UncalibratedPredictionSetup ∧
    framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget ∧
      ¬framework.targetRequiresAdditionalContactThrough
          SelectedUncalibratedTarget .nextToNextToLeading ∧
        framework.targetCalculatedAfterCalibrationAt
          (framework.potentialAt .nextToNextToLeading)
          .lowPartialWaveFit SelectedUncalibratedTarget
          .elasticPrediction
          (framework.reportedValue SelectedUncalibratedTarget) ∧
        framework.targetAgreesWithComparisonAt
          SelectedUncalibratedTarget
          (framework.reportedValue SelectedUncalibratedTarget)
          .elasticPrediction ∧
        framework.predictionStableAcrossFitProceduresAt
          SelectedUncalibratedTarget .elasticPrediction

def DeuteronCalculation
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.IteratedDynamicsResult →
    framework.LowPartialWaveCalibrationResult →
    ¬framework.deuteronBindingUsedInCalibration
        .lowPartialWaveFit ∧
      framework.targetCalculatedAfterCalibrationAt
        (framework.potentialAt .nextToNextToLeading)
        .lowPartialWaveFit .deuteronBindingEnergy
        .elasticPrediction
        (framework.reportedValue .deuteronBindingEnergy) ∧
      framework.targetCalculatedAfterCalibrationAt
        (framework.potentialAt .nextToNextToLeading)
        .lowPartialWaveFit .deuteronProperties
        .elasticPrediction
        (framework.reportedValue .deuteronProperties) ∧
      ¬framework.dStateProbabilityObservable () ∧
      framework.spuriousDeepStatesAppearFor
        (framework.potentialAt .nextToNextToLeading) ∧
      ¬framework.spuriousDeepStatesInsideRegime
        (framework.potentialAt .nextToNextToLeading)
        .elasticPrediction ∧
      ¬framework.spuriousDeepStatesAffectLowEnergyObservables
        (framework.potentialAt .nextToNextToLeading) ∧
      framework.SelectedDeuteronObservableTableAt

def DeuteronResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  ¬framework.deuteronBindingUsedInCalibration
      .lowPartialWaveFit ∧
    framework.targetCalculatedAfterCalibrationAt
      (framework.potentialAt .nextToNextToLeading)
      .lowPartialWaveFit .deuteronBindingEnergy
      .elasticPrediction
      (framework.reportedValue .deuteronBindingEnergy) ∧
    framework.targetCalculatedAfterCalibrationAt
      (framework.potentialAt .nextToNextToLeading)
      .lowPartialWaveFit .deuteronProperties
      .elasticPrediction
      (framework.reportedValue .deuteronProperties) ∧
    ¬framework.dStateProbabilityObservable () ∧
    framework.spuriousDeepStatesAppearFor
      (framework.potentialAt .nextToNextToLeading) ∧
    ¬framework.spuriousDeepStatesInsideRegime
      (framework.potentialAt .nextToNextToLeading)
      .elasticPrediction ∧
    ¬framework.spuriousDeepStatesAffectLowEnergyObservables
      (framework.potentialAt .nextToNextToLeading) ∧
    framework.SelectedDeuteronObservableTableAt

def DeltaExtensionCalculation
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.IteratedDynamicsResult →
    framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading →
      ¬framework.deltaExtensionCompleteAt
        .nextToNextToLeadingWithDelta .nextToNextToLeading ∧
      framework.deltaPotentialIteratedAt
        .nextToNextToLeadingWithDelta .elasticPrediction ∧
      ¬framework.deltaQuantitativeConclusionEstablished ()

def DeltaExtensionResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  ¬framework.deltaExtensionCompleteAt
      .nextToNextToLeadingWithDelta .nextToNextToLeading ∧
    framework.deltaPotentialIteratedAt
      .nextToNextToLeadingWithDelta .elasticPrediction ∧
    ¬framework.deltaQuantitativeConclusionEstablished ()

def CompleteScopedResult
    (framework : ChiralTwoNucleonFramework Value) : Prop :=
  framework.FiniteOrderPotentialResult ∧
    framework.RegulatedPotentialResult ∧
    framework.IteratedDynamicsResult ∧
    framework.LowPartialWaveCalibrationResult ∧
    framework.UncalibratedPredictionResult ∧
    framework.DeuteronResult ∧
    framework.DeltaExtensionResult ∧
    framework.higherOrderContactsExpectedToRepair .threeDOne

theorem imported_potential_and_renormalization_establish_finite_order_potential
    (framework : ChiralTwoNucleonFramework Value)
    (setup : framework.PotentialInputSetup)
    (calculation : framework.FiniteOrderPotentialCalculation) :
    framework.FiniteOrderPotentialResult :=
  calculation setup

theorem selected_nlo_contacts_are_suppressed_relative_to_leading_exchange
    (framework : ChiralTwoNucleonFramework Value)
    (setup : framework.PotentialInputSetup)
    (finite : framework.FiniteOrderPotentialResult) :
    framework.powerCounting.suppressedRelativeTo .elasticPrediction
      .derivativeContact .onePionExchange :=
  finite.1.1 .onePionExchange .derivativeContact
    .leading .nextToLeading
    setup.2.2.2.2.1 setup.2.2.2.2.2.1
    setup.2.2.2.2.2.2.1 setup.2.2.2.2.2.2.2

theorem regulator_calculation_retains_printed_formula_package
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (sharp : framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      framework.regulatorCompatibleWithSymmetries .exponential)
    (calculation : framework.RegulatorCalculation) :
    framework.SelectedRegulatorFormulaPackageAt := by
  exact (calculation ⟨finite, sharp, exponential⟩).2.2.2.2.2.2

theorem admissible_regulators_establish_scoped_regularized_potential
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (sharp : framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      framework.regulatorCompatibleWithSymmetries .exponential)
    (calculation : framework.RegulatorCalculation)
    (formulaPackage : framework.SelectedRegulatorFormulaPackageAt) :
    framework.RegulatedPotentialResult := by
  rcases calculation ⟨finite, sharp, exponential⟩ with
    ⟨sharpRegularized, exponentialRegularized, beyondOrder, cutoff,
      valid, outside, _⟩
  exact
    ⟨sharpRegularized, exponentialRegularized, beyondOrder, cutoff,
      valid, outside, formulaPackage⟩

theorem lippmann_Schwinger_calculation_retains_printed_formula_package
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (regulated : framework.RegulatedPotentialResult)
    (calculation : framework.LippmannSchwingerCalculation) :
    framework.SelectedLippmannSchwingerFormulaPackageAt := by
  exact (calculation ⟨finite, regulated⟩).2.2.2.2.2

theorem regulated_potential_and_ls_calculation_establish_iterated_dynamics
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (regulated : framework.RegulatedPotentialResult)
    (calculation : framework.LippmannSchwingerCalculation)
    (formulaPackage : framework.SelectedLippmannSchwingerFormulaPackageAt) :
    framework.IteratedDynamicsResult := by
  rcases calculation ⟨finite, regulated⟩ with
    ⟨notPerturbative, required, generated, scattering, bound, _⟩
  exact
    ⟨⟨finite, regulated⟩, notPerturbative, required, generated,
      scattering, bound, formulaPackage⟩

theorem low_partial_wave_fit_establishes_calibrated_contacts
    (framework : ChiralTwoNucleonFramework Value)
    (dynamics : framework.IteratedDynamicsResult)
    (calculation : framework.LowPartialWaveFitCalculation) :
    framework.LowPartialWaveCalibrationResult :=
  calculation dynamics

theorem calibrated_contacts_retain_printed_projected_channel_formulas
    (framework : ChiralTwoNucleonFramework Value)
    (calibration : framework.LowPartialWaveCalibrationResult) :
    framework.SelectedProjectedContactFormulaAt ∧
      framework.projectedContactFormulaReadout.totalContactParameterCountValue =
        9 := by
  have selected := calibration.1.2
  exact ⟨selected,
    framework.projectedContactFormulaReadout
      |>.selected_partial_wave_channels_have_exactly_nine_contact_parameters
        selected.2.2.2.2.2.1⟩

theorem excluded_target_and_partial_wave_calculation_establish_prediction
    (framework : ChiralTwoNucleonFramework Value)
    (dynamics : framework.IteratedDynamicsResult)
    (calibration : framework.LowPartialWaveCalibrationResult)
    (excluded :
      framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget)
    (parameterFree :
      ¬framework.targetRequiresAdditionalContactThrough
        SelectedUncalibratedTarget .nextToNextToLeading)
    (calculation : framework.UncalibratedPartialWaveCalculation) :
    framework.UncalibratedPredictionResult :=
  ⟨⟨dynamics, calibration⟩, excluded, parameterFree,
    calculation ⟨dynamics, calibration⟩ excluded parameterFree⟩

theorem iterated_calibrated_potential_yields_scoped_deuteron_result
    (framework : ChiralTwoNucleonFramework Value)
    (dynamics : framework.IteratedDynamicsResult)
    (calibration : framework.LowPartialWaveCalibrationResult)
    (calculation : framework.DeuteronCalculation) :
    framework.DeuteronResult :=
  calculation dynamics calibration

theorem scoped_deuteron_result_retains_printed_values_and_physical_scope
    (framework : ChiralTwoNucleonFramework Value)
    (result : framework.DeuteronResult) :
    framework.SelectedDeuteronObservableTableAt ∧
      |framework.deuteronObservableTableReadout.nnloBindingEnergyMeV -
          framework.deuteronObservableTableReadout.experimentalBindingEnergyMeV| <
        |framework.deuteronObservableTableReadout.nloBindingEnergyMeV -
          framework.deuteronObservableTableReadout.experimentalBindingEnergyMeV| ∧
        framework.deuteronObservableTableReadout.nnloBindingEnergyMeV ≠
          framework.deuteronObservableTableReadout.experimentalBindingEnergyMeV ∧
          framework.deuteronObservableTableReadout.experimentalDStateProbabilityMeasurementCount = 0 ∧
            framework.deuteronObservableTableReadout.selectedNNLOCutoffGeV <
                framework.deuteronObservableTableReadout.firstSpuriousBindingEnergyGeV ∧
              framework.deuteronObservableTableReadout.selectedNNLOCutoffGeV <
                framework.deuteronObservableTableReadout.secondSpuriousBindingEnergyGeV := by
  have selected := result.2.2.2.2.2.2.2
  rcases selected.2 with ⟨binding, _rows, dState, cutoffs, states⟩
  have improvement := framework.deuteronObservableTableReadout
    |>.nnlo_binding_improves_without_becoming_exact binding
  have outside := framework.deuteronObservableTableReadout
    |>.reported_deep_states_lie_above_the_selected_nnlo_cutoff cutoffs states
  exact ⟨selected, improvement.1, improvement.2, dState.2.2,
    outside.1, outside.2⟩

theorem incomplete_delta_extension_retains_qualified_status
    (framework : ChiralTwoNucleonFramework Value)
    (dynamics : framework.IteratedDynamicsResult)
    (selected :
      framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading)
    (calculation : framework.DeltaExtensionCalculation) :
    framework.DeltaExtensionResult :=
  calculation dynamics selected

def toEffectiveInteractionDynamicsContext
    (framework : ChiralTwoNucleonFramework Value) :
    EffectiveInteractionDynamicsContext
      Contribution Order Regime Potential FullDynamics where
  selectedRegime := .elasticPrediction
  selectedOrder := .nextToNextToLeading
  selectedDynamics := framework.selectedFullDynamics
  powerCounting := framework.powerCounting
  interactionAt := framework.potentialAt
  interactionConstructedPerturbativelyThrough :=
    fun potential regime order =>
      potential = framework.potentialAt order ∧
        framework.potentialConstructedPerturbativelyThrough
          potential regime order
  fullDynamicsPerturbativeAt := framework.fullDynamicsPerturbativeAt
  interactionIterationRequiredForAt :=
    framework.potentialIterationRequiredForAt
  fullDynamicsGeneratedByIterationOf :=
    framework.fullDynamicsGeneratedByIterationOf

def sharedEffectiveInteractionModel
    (framework : ChiralTwoNucleonFramework Value) :
    EffectiveInteractionModel Potential FullDynamics Order Regime :=
  framework.toEffectiveInteractionDynamicsContext.selectedModel

theorem effective_interaction_model_retains_paper_semantics
    (framework : ChiralTwoNucleonFramework Value) :
    framework.toEffectiveInteractionDynamicsContext
      |>.SelectedEffectiveInteractionSemanticsAt
        framework.sharedEffectiveInteractionModel :=
  rfl

def toEffectiveInteractionDynamicsInterpretation
    (framework : ChiralTwoNucleonFramework Value) :
    EffectiveInteractionDynamicsInterpretation
      TheoryRole PhysicalSystem Potential FullDynamics Order Regime where
  theoryUsesEffectiveInteractionModel := fun theory model =>
    theory = .iteratedChiralTwoNucleonEFT ∧
      model = framework.sharedEffectiveInteractionModel ∧
      framework.potentialValidAt model.interaction model.regime
  effectiveInteractionModelRepresentsWorld := fun model world =>
    world = .selectedLowEnergyTwoNucleonSystem ∧
      model = framework.sharedEffectiveInteractionModel ∧
      framework.potentialValidAt model.interaction model.regime
  theoryFullDynamicsPerturbativeAt :=
    fun _ dynamics regime =>
      framework.fullDynamicsPerturbativeAt dynamics regime
  theoryFullDynamicsGeneratedByIterationOf :=
    fun _ potential dynamics regime =>
      framework.fullDynamicsGeneratedByIterationOf
        potential dynamics regime
  physicalFullDynamicsPerturbativeAt :=
    fun _ dynamics regime =>
      framework.fullDynamicsPerturbativeAt dynamics regime
  physicalFullDynamicsGeneratedByIterationOf :=
    fun potential dynamics _ regime =>
      framework.fullDynamicsGeneratedByIterationOf
        potential dynamics regime

theorem finite_potential_realizes_shared_finite_order_interaction
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult) :
    framework.toEffectiveInteractionDynamicsContext
      |>.FiniteOrderInteractionAt
        framework.sharedEffectiveInteractionModel :=
  ⟨finite.1, finite.2.1, ⟨rfl, finite.2.2.2.1⟩⟩

theorem ls_solution_realizes_shared_iterative_completion
    (framework : ChiralTwoNucleonFramework Value)
    (dynamics : framework.IteratedDynamicsResult) :
    framework.toEffectiveInteractionDynamicsContext
      |>.IterativeDynamicsCompletionAt
        framework.sharedEffectiveInteractionModel :=
  ⟨dynamics.2.2.1, dynamics.2.2.2.1⟩

theorem egm_inputs_make_shared_mixed_dynamics_route_applicable
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (dynamics : framework.IteratedDynamicsResult) :
    framework.toEffectiveInteractionDynamicsContext
      |>.MixedInteractionDynamicsRouteAt
        framework.sharedEffectiveInteractionModel :=
  framework.toEffectiveInteractionDynamicsContext
    |>.finite_interaction_and_iteration_make_mixed_route_applicable
      framework.effective_interaction_model_retains_paper_semantics
      (framework.finite_potential_realizes_shared_finite_order_interaction
        finite)
      dynamics.2.1
      (framework.ls_solution_realizes_shared_iterative_completion dynamics)

/-- Part II's raw calculation chain realizes the ordinary reduction. -/
theorem
    egm1999_source_inputs_realize_effective_interaction_derivational_reduction
    (framework : ChiralTwoNucleonFramework Value)
    (setup : framework.PotentialInputSetup)
    (finiteCalculation : framework.FiniteOrderPotentialCalculation)
    (sharp : framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : framework.RegulatorCalculation)
    (lippmannSchwingerCalculation : framework.LippmannSchwingerCalculation) :
    framework.sharedEffectiveInteractionModel
      |>.DirectEffectiveInteractionDerivationalReductionAt := by
  have finite :=
    framework
      |>.imported_potential_and_renormalization_establish_finite_order_potential
        setup finiteCalculation
  have regulatorFormula :=
    framework.regulator_calculation_retains_printed_formula_package
      finite sharp exponential regulatorCalculation
  have regulated :=
    framework
      |>.admissible_regulators_establish_scoped_regularized_potential
        finite sharp exponential regulatorCalculation regulatorFormula
  have lippmannSchwingerFormula :=
    framework.lippmann_Schwinger_calculation_retains_printed_formula_package
      finite regulated lippmannSchwingerCalculation
  have dynamics :=
    framework
      |>.regulated_potential_and_ls_calculation_establish_iterated_dynamics
        finite regulated lippmannSchwingerCalculation
          lippmannSchwingerFormula
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.applicable_mixed_route_realizes_effective_interaction_derivational_reduction
  exact
    framework.egm_inputs_make_shared_mixed_dynamics_route_applicable
      finite dynamics

/--
Part II's raw imported-potential/regulation/iteration chain structurally
explains the selected mixed organization without consuming an established
endpoint or derivational-reduction wrapper.
-/
theorem
    egm1999_source_inputs_realize_structural_effective_interaction_dynamics_explanation
    (framework : ChiralTwoNucleonFramework Value)
    (setup : framework.PotentialInputSetup)
    (finiteCalculation : framework.FiniteOrderPotentialCalculation)
    (sharp : framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : framework.RegulatorCalculation)
    (lippmannSchwingerCalculation : framework.LippmannSchwingerCalculation) :
    framework.toEffectiveInteractionDynamicsContext
      |>.DirectStructuralEffectiveInteractionDynamicsExplanationAt
        framework.sharedEffectiveInteractionModel := by
  have finite :=
    framework
      |>.imported_potential_and_renormalization_establish_finite_order_potential
        setup finiteCalculation
  have regulatorFormula :=
    framework.regulator_calculation_retains_printed_formula_package
      finite sharp exponential regulatorCalculation
  have regulated :=
    framework
      |>.admissible_regulators_establish_scoped_regularized_potential
        finite sharp exponential regulatorCalculation regulatorFormula
  have lippmannSchwingerFormula :=
    framework.lippmann_Schwinger_calculation_retains_printed_formula_package
      finite regulated lippmannSchwingerCalculation
  have dynamics :=
    framework
      |>.regulated_potential_and_ls_calculation_establish_iterated_dynamics
        finite regulated lippmannSchwingerCalculation
          lippmannSchwingerFormula
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.applicable_mixed_route_realizes_structural_effective_interaction_dynamics_explanation
  exact
    framework.egm_inputs_make_shared_mixed_dynamics_route_applicable
      finite dynamics

/--
The imported-potential, renormalization, regulation, and Lippmann-Schwinger
chain realizes the source-sensitive reduction without any calibration,
prediction, deuteron, Delta-extension, or terminal shared-result premise.
-/
theorem
    egm1999_source_inputs_realize_source_effective_interaction_derivational_reduction
    (framework : ChiralTwoNucleonFramework Value)
    (setup : framework.PotentialInputSetup)
    (finiteCalculation : framework.FiniteOrderPotentialCalculation)
    (sharp : framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : framework.RegulatorCalculation)
    (lippmannSchwingerCalculation : framework.LippmannSchwingerCalculation) :
    framework.sharedEffectiveInteractionModel
      |>.DirectSourceEffectiveInteractionDerivationalReductionAt
        .renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution
        framework.EGM1999EffectiveInteractionDerivationObtains := by
  have finite :=
    framework
      |>.imported_potential_and_renormalization_establish_finite_order_potential
        setup finiteCalculation
  have regulatorFormula :=
    framework.regulator_calculation_retains_printed_formula_package
      finite sharp exponential regulatorCalculation
  have regulated :=
    framework
      |>.admissible_regulators_establish_scoped_regularized_potential
        finite sharp exponential regulatorCalculation regulatorFormula
  have lippmannSchwingerFormula :=
    framework.lippmann_Schwinger_calculation_retains_printed_formula_package
      finite regulated lippmannSchwingerCalculation
  have dynamics :=
    framework
      |>.regulated_potential_and_ls_calculation_establish_iterated_dynamics
        finite regulated lippmannSchwingerCalculation
          lippmannSchwingerFormula
  have sourceRealized :
      framework.EGM1999EffectiveInteractionDerivationObtains
        .renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution :=
    ⟨setup, finiteCalculation, sharp, exponential,
      regulatorCalculation, lippmannSchwingerCalculation⟩
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.source_derivation_and_applicable_mixed_route_realize_source_effective_interaction_derivational_reduction
        .renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution
        framework.EGM1999EffectiveInteractionDerivationObtains
        sourceRealized
  exact
    framework.egm_inputs_make_shared_mixed_dynamics_route_applicable
      finite dynamics

/--
Part II's typed imported-potential/regulator/Lippmann-Schwinger source
relation realizes the source-sensitive structural explanation without
consuming an established organization, ordinary explanation, or reduction.
-/
theorem
    egm1999_source_inputs_realize_source_structural_effective_interaction_dynamics_explanation
    (framework : ChiralTwoNucleonFramework Value)
    (setup : framework.PotentialInputSetup)
    (finiteCalculation : framework.FiniteOrderPotentialCalculation)
    (sharp : framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : framework.RegulatorCalculation)
    (lippmannSchwingerCalculation : framework.LippmannSchwingerCalculation) :
    framework.toEffectiveInteractionDynamicsContext
      |>.DirectSourceStructuralEffectiveInteractionDynamicsExplanationAt
        framework.sharedEffectiveInteractionModel
          .renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution
            framework.EGM1999EffectiveInteractionDerivationObtains := by
  have finite :=
    framework
      |>.imported_potential_and_renormalization_establish_finite_order_potential
        setup finiteCalculation
  have regulatorFormula :=
    framework.regulator_calculation_retains_printed_formula_package
      finite sharp exponential regulatorCalculation
  have regulated :=
    framework
      |>.admissible_regulators_establish_scoped_regularized_potential
        finite sharp exponential regulatorCalculation regulatorFormula
  have lippmannSchwingerFormula :=
    framework.lippmann_Schwinger_calculation_retains_printed_formula_package
      finite regulated lippmannSchwingerCalculation
  have dynamics :=
    framework
      |>.regulated_potential_and_ls_calculation_establish_iterated_dynamics
        finite regulated lippmannSchwingerCalculation
          lippmannSchwingerFormula
  have sourceRealized :
      framework.EGM1999EffectiveInteractionDerivationObtains
        .renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution :=
    ⟨setup, finiteCalculation, sharp, exponential,
      regulatorCalculation, lippmannSchwingerCalculation⟩
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.source_derivation_and_applicable_mixed_route_realize_source_structural_effective_interaction_dynamics_explanation
        .renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution
        framework.EGM1999EffectiveInteractionDerivationObtains
        sourceRealized
  exact
    framework.egm_inputs_make_shared_mixed_dynamics_route_applicable
      finite dynamics

theorem egm_potential_realizes_shared_mixed_interaction_dynamics
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (dynamics : framework.IteratedDynamicsResult) :
    framework.toEffectiveInteractionDynamicsContext
      |>.EstablishedMixedInteractionDynamicsAt
        framework.sharedEffectiveInteractionModel :=
  let finiteInteraction :=
    framework.finite_potential_realizes_shared_finite_order_interaction finite
  let iteration :=
    framework.ls_solution_realizes_shared_iterative_completion dynamics
  ⟨framework.effective_interaction_model_retains_paper_semantics,
    rfl, finiteInteraction.1, finiteInteraction.2.1,
    finiteInteraction.2.2, dynamics.2.1, iteration.1, iteration.2⟩

/--
The finite NNLO potential and iterated Lippmann-Schwinger dynamics realize
the direct shared route with all selected indices and semantic relations in
use. The source distinction is stated in Sec. 1 and implemented by the
regularized equations in Sec. 3.
-/
theorem egm_potential_exhibits_nonvacuous_shared_effective_interaction_route
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (dynamics : framework.IteratedDynamicsResult) :
    framework.sharedEffectiveInteractionModel
      |>.NonvacuousEffectiveInteractionDynamicsAt :=
  framework.toEffectiveInteractionDynamicsContext
    |>.established_organization_exhibits_nonvacuous_effective_interaction_route
      (framework.egm_potential_realizes_shared_mixed_interaction_dynamics
        finite dynamics)

theorem established_egm_potential_realizes_every_shared_technical_claim
    (framework : ChiralTwoNucleonFramework Value)
    (established :
      framework.toEffectiveInteractionDynamicsContext
        |>.EstablishedMixedInteractionDynamicsAt
          framework.sharedEffectiveInteractionModel) :
    ∀ claim,
      framework.toEffectiveInteractionDynamicsContext
        |>.TechnicalClaimHoldsAt
          framework.sharedEffectiveInteractionModel claim :=
  framework.toEffectiveInteractionDynamicsContext
    |>.established_organization_realizes_every_shared_technical_claim
      established

theorem egm_dynamics_model_inputs_establish_theory_model_grounding
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (valid :
      framework.potentialValidAt
        (framework.potentialAt .nextToNextToLeading)
        .elasticPrediction) :
    framework.toEffectiveInteractionDynamicsContext
      |>.TheoryModelGroundingAt
        framework.toEffectiveInteractionDynamicsInterpretation
        .iteratedChiralTwoNucleonEFT
        .selectedLowEnergyTwoNucleonSystem
        framework.sharedEffectiveInteractionModel := by
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.theory_model_inputs_establish_grounding
        framework.toEffectiveInteractionDynamicsInterpretation
  · exact
      ⟨framework.effective_interaction_model_retains_paper_semantics,
        framework.finite_potential_realizes_shared_finite_order_interaction
          finite⟩
  · exact ⟨rfl, rfl, valid⟩
  · exact ⟨rfl, rfl, valid⟩
  · intro claim modelConclusion
    cases claim with
    | fullDynamicsRequireNonperturbativeTreatment =>
        exact modelConclusion.2.2
    | fullDynamicsGeneratedByIteration =>
        exact modelConclusion.2.2
  · intro claim modelConclusion
    cases claim with
    | fullDynamicsRequireNonperturbativeTreatment =>
        exact modelConclusion.2.2
    | fullDynamicsGeneratedByIteration =>
        exact modelConclusion.2.2

theorem egm_dynamics_establishes_grounded_shared_mixed_dynamics
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (dynamics : framework.IteratedDynamicsResult) :
    framework.toEffectiveInteractionDynamicsContext
      |>.TheoryModelGroundedMixedInteractionDynamicsAt
        framework.toEffectiveInteractionDynamicsInterpretation
        .iteratedChiralTwoNucleonEFT
        .selectedLowEnergyTwoNucleonSystem
        framework.sharedEffectiveInteractionModel := by
  have established :=
    framework.egm_potential_realizes_shared_mixed_interaction_dynamics
      finite dynamics
  have valid := dynamics.1.2.2.2.2.2.1
  exact
    framework.toEffectiveInteractionDynamicsContext
      |>.established_organization_and_grounding_establish_theory_model_grounded_dynamics
        framework.toEffectiveInteractionDynamicsInterpretation
        established
        (framework.egm_dynamics_model_inputs_establish_theory_model_grounding
          finite valid)

theorem grounded_egm_dynamics_transfers_every_shared_dynamics_claim
    (framework : ChiralTwoNucleonFramework Value)
    (grounded :
      framework.toEffectiveInteractionDynamicsContext
        |>.TheoryModelGroundedMixedInteractionDynamicsAt
          framework.toEffectiveInteractionDynamicsInterpretation
          .iteratedChiralTwoNucleonEFT
          .selectedLowEnergyTwoNucleonSystem
          framework.sharedEffectiveInteractionModel) :
    ∀ claim,
      (framework.toEffectiveInteractionDynamicsContext
          |>.toTheoryModelContext
            framework.toEffectiveInteractionDynamicsInterpretation
          |>.theoryEntails
            (effectiveInteractionTheoryAt
              TheoryRole.iteratedChiralTwoNucleonEFT
              framework.sharedEffectiveInteractionModel)
            claim
              (framework.selectedFullDynamics,
                Regime.elasticPrediction)) ∧
        (framework.toEffectiveInteractionDynamicsContext
          |>.toTheoryModelContext
            framework.toEffectiveInteractionDynamicsInterpretation
          |>.trueIn
            (effectiveInteractionWorldAt
              PhysicalSystem.selectedLowEnergyTwoNucleonSystem
              framework.sharedEffectiveInteractionModel)
            claim
              (framework.selectedFullDynamics,
                Regime.elasticPrediction)) :=
  framework.toEffectiveInteractionDynamicsContext
    |>.grounded_dynamics_transfers_all_full_dynamics_claims_to_theory_and_world
      grounded

def toPostCalibrationPredictionContext
    (framework : ChiralTwoNucleonFramework Value) :
    PostCalibrationPredictionContext
      Potential Calibration Target Regime where
  selectedDescription := framework.potentialAt .nextToNextToLeading
  selectedCalibration := .lowPartialWaveFit
  selectedTarget := SelectedUncalibratedTarget
  selectedRegime := .elasticPrediction
  descriptionValidAt := framework.potentialValidAt
  calibrationFixesSelectedInputAt :=
    fun calibration potential regime =>
      framework.calibrationFixesContactsAt
        calibration potential .lowEnergyCalibration ∧
      regime = .elasticPrediction
  targetOutsideCalibrationAt :=
    fun calibration _potential target regime =>
      framework.targetExcludedFromCalibration calibration target ∧
      regime = .elasticPrediction
  noAdditionalCalibrationRequiredAt :=
    fun _calibration _potential target regime =>
      ¬framework.targetRequiresAdditionalContactThrough
          target .nextToNextToLeading ∧
        regime = .elasticPrediction
  targetPredictedAt :=
    fun potential calibration target regime =>
      framework.targetCalculatedAfterCalibrationAt
        potential calibration target regime
        (framework.reportedValue target)

def postCalibrationPredictionModel
    (framework : ChiralTwoNucleonFramework Value) :
    PostCalibrationPredictionModel
      Potential Calibration Target Regime :=
  framework.toPostCalibrationPredictionContext.selectedModel

theorem post_calibration_prediction_model_retains_paper_semantics
    (framework : ChiralTwoNucleonFramework Value) :
    framework.toPostCalibrationPredictionContext
      |>.SelectedPostCalibrationPredictionSemanticsAt
        framework.postCalibrationPredictionModel :=
  rfl

def toPostCalibrationPredictionInterpretation
    (framework : ChiralTwoNucleonFramework Value) :
    PostCalibrationPredictionInterpretation
      TheoryRole PhysicalSystem Potential Calibration Target Regime where
  theoryUsesPredictionModel := fun theory model =>
    theory = .iteratedChiralTwoNucleonEFT ∧
      model = framework.postCalibrationPredictionModel ∧
      framework.potentialValidAt model.description model.regime
  predictionModelRepresentsWorld := fun model world =>
    world = .selectedLowEnergyTwoNucleonSystem ∧
      model = framework.postCalibrationPredictionModel ∧
      framework.potentialValidAt model.description model.regime
  theoryClaim := fun _ model claim =>
    framework.toPostCalibrationPredictionContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toPostCalibrationPredictionContext.ClaimHoldsAt model claim

theorem uncalibrated_target_inputs_realize_shared_prediction_setup
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.toPostCalibrationPredictionContext
      |>.PredictionSetupAt
        framework.postCalibrationPredictionModel := by
  have valid := prediction.1.1.1.2.2.2.2.2.1
  have fitted := prediction.1.2.2.2.2.2.2.2.2.2.1
  exact
    ⟨valid,
      ⟨fitted, rfl⟩,
      ⟨prediction.2.1, rfl⟩,
      ⟨prediction.2.2.1, rfl⟩⟩

theorem uncalibrated_partial_wave_realizes_shared_target_calculation
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.toPostCalibrationPredictionContext
      |>.TargetPredictionCalculationAt
        framework.postCalibrationPredictionModel := by
  intro _setup
  exact prediction.2.2.2.1

theorem uncalibrated_target_inputs_make_shared_prediction_route_applicable
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.toPostCalibrationPredictionContext
      |>.PostCalibrationPredictionRouteApplicableAt
        framework.postCalibrationPredictionModel :=
  framework.toPostCalibrationPredictionContext
    |>.setup_and_calculation_make_route_applicable
      framework.post_calibration_prediction_model_retains_paper_semantics
      (framework
        |>.uncalibrated_target_inputs_realize_shared_prediction_setup
          prediction)
      (framework
        |>.uncalibrated_partial_wave_realizes_shared_target_calculation
          prediction)

theorem uncalibrated_partial_wave_realizes_shared_post_calibration_prediction
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.toPostCalibrationPredictionContext
      |>.EstablishedPostCalibrationPredictionAt
        framework.postCalibrationPredictionModel :=
  framework.toPostCalibrationPredictionContext
    |>.applicable_route_establishes_post_calibration_prediction
      (framework
        |>.uncalibrated_target_inputs_make_shared_prediction_route_applicable
          prediction)

/--
The selected NNLO partial-wave route directly realizes the shared
post-calibration prediction at its named model: the valid potential, fitted
low-wave calibration, excluded three-D-one target, no-contact claim, and
calculated target prediction hold together.

Primary-source anchors: arXiv v1 pp. 9-15, especially section 5.1.3 on the
parameter-free three-D-one description and the summary's separation of fitted
S/P waves from parameter-free D-wave predictions.
-/
theorem
    uncalibrated_partial_wave_exhibits_nonvacuous_shared_post_calibration_prediction
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.postCalibrationPredictionModel
      |>.NonvacuousPostCalibrationPredictionAt :=
  framework.toPostCalibrationPredictionContext
    |>.established_prediction_exhibits_nonvacuous_post_calibration_route
      (framework
        |>.uncalibrated_partial_wave_realizes_shared_post_calibration_prediction
          prediction)

/--
The raw excluded-partial-wave route structurally explains the selected shared
post-calibration prediction without consuming the established endpoint.
-/
theorem
    uncalibrated_target_inputs_realize_structural_post_calibration_prediction_explanation
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.toPostCalibrationPredictionContext
      |>.DirectStructuralPostCalibrationPredictionExplanationAt
        framework.postCalibrationPredictionModel :=
  framework.toPostCalibrationPredictionContext
    |>.applicable_route_realizes_structural_post_calibration_prediction_explanation
      (framework
        |>.uncalibrated_target_inputs_make_shared_prediction_route_applicable
          prediction)

/-!
EGM's source-sensitive relation preserves the route in arXiv v1 pp. 9-15:
the NNLO potential is valid in the elastic regime, low partial waves fix the
contact parameters, the selected three-D-one target lies outside that fit,
no additional contact is available at the declared order, and the target is
calculated after calibration. It stores no shared established prediction.
-/
def egm1999PostCalibrationPredictionDerivationObtains
    (framework : ChiralTwoNucleonFramework Value) :
    EGM1999PostCalibrationPredictionDerivation → Prop
  | .lowPartialWaveContactFitAndParameterFreeThreeDOnePrediction =>
      framework.UncalibratedPredictionResult

/--
EGM's typed source derivation reconstructs the raw shared route rather than
storing an established post-calibration prediction.
-/
theorem
    egm1999_post_calibration_source_derivation_makes_shared_route_applicable
    (framework : ChiralTwoNucleonFramework Value)
    (source :
      framework.egm1999PostCalibrationPredictionDerivationObtains
        .lowPartialWaveContactFitAndParameterFreeThreeDOnePrediction) :
    framework.toPostCalibrationPredictionContext
      |>.PostCalibrationPredictionRouteApplicableAt
        framework.postCalibrationPredictionModel :=
  framework.uncalibrated_target_inputs_make_shared_prediction_route_applicable
    source

/--
The original low-wave contact fit and parameter-free three-D-one prediction
realize the source-sensitive shared explanation without consuming the
established endpoint or ordinary explanation.
-/
theorem
    low_partial_wave_contact_fit_and_parameter_free_three_d_one_prediction_realize_source_structural_post_calibration_prediction_explanation
    (framework : ChiralTwoNucleonFramework Value)
    (source :
      framework.egm1999PostCalibrationPredictionDerivationObtains
        .lowPartialWaveContactFitAndParameterFreeThreeDOnePrediction) :
    framework.toPostCalibrationPredictionContext
      |>.DirectSourceStructuralPostCalibrationPredictionExplanationAt
        framework.postCalibrationPredictionModel
        EGM1999PostCalibrationPredictionDerivation.lowPartialWaveContactFitAndParameterFreeThreeDOnePrediction
        framework.egm1999PostCalibrationPredictionDerivationObtains :=
  framework.toPostCalibrationPredictionContext
    |>.source_derivation_and_applicable_route_realize_source_structural_post_calibration_prediction_explanation
      .lowPartialWaveContactFitAndParameterFreeThreeDOnePrediction
      framework.egm1999PostCalibrationPredictionDerivationObtains
      source
      (framework
        |>.egm1999_post_calibration_source_derivation_makes_shared_route_applicable
          source)

/-- The excluded partial-wave target forms an active neutral prediction sector. -/
theorem uncalibrated_partial_wave_realizes_active_prediction_sector
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.postCalibrationPredictionModel
      |>.DirectActivePostCalibrationPredictionAt :=
  framework.toPostCalibrationPredictionContext
    |>.established_prediction_realizes_active_prediction_sector
      (framework
        |>.uncalibrated_partial_wave_realizes_shared_post_calibration_prediction
          prediction)

/--
The v1 abstract and Introduction select the NNLO chiral two-nucleon potential
in its elastic prediction regime before fitting low partial waves or
calculating excluded targets. Potential validity therefore grounds the model
independently of the post-calibration prediction route.
-/
theorem potential_model_inputs_establish_theory_model_grounding
    (framework : ChiralTwoNucleonFramework Value)
    (valid :
      framework.potentialValidAt
        (framework.potentialAt .nextToNextToLeading)
        .elasticPrediction) :
    framework.toPostCalibrationPredictionContext
      |>.TheoryModelGroundingAt
        framework.toPostCalibrationPredictionInterpretation
        .iteratedChiralTwoNucleonEFT
        .selectedLowEnergyTwoNucleonSystem
        framework.postCalibrationPredictionModel := by
  have theoryUse :
      framework.toPostCalibrationPredictionInterpretation
        |>.theoryUsesPredictionModel
          .iteratedChiralTwoNucleonEFT
          framework.postCalibrationPredictionModel :=
    ⟨rfl, rfl, valid⟩
  have worldRepresentation :
      framework.toPostCalibrationPredictionInterpretation
        |>.predictionModelRepresentsWorld
          framework.postCalibrationPredictionModel
          .selectedLowEnergyTwoNucleonSystem :=
    ⟨rfl, rfl, valid⟩
  apply
    framework.toPostCalibrationPredictionContext
      |>.theory_model_inputs_establish_grounding
  · exact
      ⟨framework.post_calibration_prediction_model_retains_paper_semantics,
        valid⟩
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem uncalibrated_partial_wave_establishes_grounded_shared_prediction
    (framework : ChiralTwoNucleonFramework Value)
    (prediction : framework.UncalibratedPredictionResult) :
    framework.toPostCalibrationPredictionContext
      |>.TheoryModelGroundedPostCalibrationPredictionAt
        framework.toPostCalibrationPredictionInterpretation
        .iteratedChiralTwoNucleonEFT
        .selectedLowEnergyTwoNucleonSystem
        framework.postCalibrationPredictionModel := by
  have established :=
    framework
      |>.uncalibrated_partial_wave_realizes_shared_post_calibration_prediction
        prediction
  exact
    framework.toPostCalibrationPredictionContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toPostCalibrationPredictionInterpretation
        established
        (framework
          |>.potential_model_inputs_establish_theory_model_grounding
            prediction.1.1.1.2.2.2.2.2.1)

theorem grounded_uncalibrated_prediction_transfers_every_shared_claim
    (framework : ChiralTwoNucleonFramework Value)
    (grounded :
      framework.toPostCalibrationPredictionContext
        |>.TheoryModelGroundedPostCalibrationPredictionAt
          framework.toPostCalibrationPredictionInterpretation
          .iteratedChiralTwoNucleonEFT
          .selectedLowEnergyTwoNucleonSystem
          framework.postCalibrationPredictionModel) :
    ∀ claim,
      (framework.toPostCalibrationPredictionContext
        |>.toTheoryModelContext
          framework.toPostCalibrationPredictionInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.PostCalibrationPredictionContext.predictionTheoryAt
            TheoryRole.iteratedChiralTwoNucleonEFT
            framework.postCalibrationPredictionModel)
          claim ()) ∧
        (framework.toPostCalibrationPredictionContext
          |>.toTheoryModelContext
            framework.toPostCalibrationPredictionInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.PostCalibrationPredictionContext.predictionWorldAt
              PhysicalSystem.selectedLowEnergyTwoNucleonSystem
              framework.postCalibrationPredictionModel)
            claim ()) :=
  framework.toPostCalibrationPredictionContext
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world grounded

/--
The complete paper assessment is a conjunction of the separately established
routes. This assembly theorem deliberately consumes their proposition-valued
outputs rather than replaying the imported potential, regulator, fit, and
numerical calculations.
-/
theorem established_route_outputs_assemble_complete_scoped_result
    (framework : ChiralTwoNucleonFramework Value)
    (finite : framework.FiniteOrderPotentialResult)
    (regulated : framework.RegulatedPotentialResult)
    (dynamics : framework.IteratedDynamicsResult)
    (calibration : framework.LowPartialWaveCalibrationResult)
    (prediction : framework.UncalibratedPredictionResult)
    (deuteron : framework.DeuteronResult)
    (delta : framework.DeltaExtensionResult)
    (higherOrderRepair :
      framework.higherOrderContactsExpectedToRepair .threeDOne) :
    framework.CompleteScopedResult :=
  ⟨finite, regulated, dynamics, calibration, prediction,
    deuteron, delta, higherOrderRepair⟩

theorem independent_routes_establish_complete_scoped_result
    (framework : ChiralTwoNucleonFramework Value)
    (setup : framework.PotentialInputSetup)
    (potentialCalculation : framework.FiniteOrderPotentialCalculation)
    (sharp : framework.regulatorCompatibleWithSymmetries .sharp)
    (exponential :
      framework.regulatorCompatibleWithSymmetries .exponential)
    (regulatorCalculation : framework.RegulatorCalculation)
    (dynamicsCalculation : framework.LippmannSchwingerCalculation)
    (fitCalculation : framework.LowPartialWaveFitCalculation)
    (excluded :
      framework.targetExcludedFromCalibration
        .lowPartialWaveFit SelectedUncalibratedTarget)
    (parameterFree :
      ¬framework.targetRequiresAdditionalContactThrough
        SelectedUncalibratedTarget .nextToNextToLeading)
    (predictionCalculation : framework.UncalibratedPartialWaveCalculation)
    (deuteronCalculation : framework.DeuteronCalculation)
    (selected :
      framework.potentialAt .nextToNextToLeading =
        .nextToNextToLeading)
    (deltaCalculation : framework.DeltaExtensionCalculation)
    (higherOrderRepair :
      framework.higherOrderContactsExpectedToRepair .threeDOne) :
    framework.CompleteScopedResult := by
  have finite :=
    framework
      |>.imported_potential_and_renormalization_establish_finite_order_potential
        setup potentialCalculation
  have regulatorFormula :=
    framework.regulator_calculation_retains_printed_formula_package
      finite sharp exponential regulatorCalculation
  have regulated :=
    framework
      |>.admissible_regulators_establish_scoped_regularized_potential
        finite sharp exponential regulatorCalculation regulatorFormula
  have lippmannSchwingerFormula :=
    framework.lippmann_Schwinger_calculation_retains_printed_formula_package
      finite regulated dynamicsCalculation
  have dynamics :=
    framework
      |>.regulated_potential_and_ls_calculation_establish_iterated_dynamics
        finite regulated dynamicsCalculation lippmannSchwingerFormula
  have calibration :=
    framework.low_partial_wave_fit_establishes_calibrated_contacts
      dynamics fitCalculation
  have prediction :=
    framework
      |>.excluded_target_and_partial_wave_calculation_establish_prediction
        dynamics calibration excluded parameterFree predictionCalculation
  have deuteron :=
    framework.iterated_calibrated_potential_yields_scoped_deuteron_result
      dynamics calibration deuteronCalculation
  have delta :=
    framework.incomplete_delta_extension_retains_qualified_status
      dynamics selected deltaCalculation
  exact
    framework.established_route_outputs_assemble_complete_scoped_result
      finite regulated dynamics calibration prediction deuteron delta
        higherOrderRepair

namespace Countermodels

structure ReducedTwoNucleonPredictionScopeModel where
  calibrationResidualValue : Real
  uncalibratedTargetResidualValue : Real
  observedTargetValue : Real
  firstCutoffPredictionValue : Real
  secondCutoffPredictionValue : Real
  deepStateBindingScaleValue : Real
  eftBreakdownScaleValue : Real
  lowEnergyShiftValue : Real
  lowerOrderErrorValue : Real
  higherOrderErrorValue : Real
  exactTheoryResidualValue : Real

def HasLowEnergyFitAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  model.calibrationResidualValue = 0

def HasCalculatedUncalibratedTargetAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  model.uncalibratedTargetResidualValue = 0

def HasOneSuccessfulPredictionAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  model.firstCutoffPredictionValue = model.observedTargetValue

def HasCutoffIndependentPredictionAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  model.firstCutoffPredictionValue = model.secondCutoffPredictionValue

def HasOutOfRegimeDeepStateAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  0 < model.eftBreakdownScaleValue ∧
    model.eftBreakdownScaleValue < model.deepStateBindingScaleValue

def HasAffectedLowEnergyObservableAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  model.lowEnergyShiftValue ≠ 0

def HasOrderByOrderImprovementAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  0 ≤ model.higherOrderErrorValue ∧
    model.higherOrderErrorValue < model.lowerOrderErrorValue

def HasExactUnderlyingTheoryAt
    (model : ReducedTwoNucleonPredictionScopeModel) : Prop :=
  model.exactTheoryResidualValue = 0

def reducedTwoNucleonPredictionScope :
    ReducedTwoNucleonPredictionScopeModel where
  calibrationResidualValue := 0
  uncalibratedTargetResidualValue := 1
  observedTargetValue := 0
  firstCutoffPredictionValue := 0
  secondCutoffPredictionValue := 1
  deepStateBindingScaleValue := 10
  eftBreakdownScaleValue := 1
  lowEnergyShiftValue := 0
  lowerOrderErrorValue := 1
  higherOrderErrorValue := 1 / 2
  exactTheoryResidualValue := 1

theorem low_energy_fit_does_not_calculate_an_uncalibrated_target :
    HasLowEnergyFitAt reducedTwoNucleonPredictionScope ∧
      ¬HasCalculatedUncalibratedTargetAt
        reducedTwoNucleonPredictionScope := by
  norm_num [HasLowEnergyFitAt, HasCalculatedUncalibratedTargetAt,
    reducedTwoNucleonPredictionScope]

theorem one_successful_prediction_does_not_establish_cutoff_independence :
    HasOneSuccessfulPredictionAt reducedTwoNucleonPredictionScope ∧
      ¬HasCutoffIndependentPredictionAt
        reducedTwoNucleonPredictionScope := by
  norm_num [HasOneSuccessfulPredictionAt,
    HasCutoffIndependentPredictionAt, reducedTwoNucleonPredictionScope]

theorem an_out_of_regime_deep_state_need_not_spoil_low_energy_observables :
    HasOutOfRegimeDeepStateAt reducedTwoNucleonPredictionScope ∧
      ¬HasAffectedLowEnergyObservableAt
        reducedTwoNucleonPredictionScope := by
  norm_num [HasOutOfRegimeDeepStateAt, HasAffectedLowEnergyObservableAt,
    reducedTwoNucleonPredictionScope]

theorem order_by_order_improvement_does_not_establish_exact_underlying_theory :
    HasOrderByOrderImprovementAt reducedTwoNucleonPredictionScope ∧
      ¬HasExactUnderlyingTheoryAt reducedTwoNucleonPredictionScope := by
  norm_num [HasOrderByOrderImprovementAt, HasExactUnderlyingTheoryAt,
    reducedTwoNucleonPredictionScope]

def egmPostCalibrationPredictionModel :
    PhysicsLogic.Framework.PostCalibrationPredictionModel Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  descriptionValidAt := fun _ _ => True
  calibrationFixesSelectedInputAt := fun _ _ _ => True
  targetOutsideCalibrationAt := fun _ _ _ _ => True
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => True
  targetPredictedAt := fun _ _ _ _ => True

noncomputable def egmPostCalibrationEmpiricalReadout :
    PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout
      Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  calibrationResidualValue := 0
  targetCalculationResidualValue := 0
  predictedTargetValue :=
    reducedTwoNucleonPredictionScope.firstCutoffPredictionValue
  observedTargetValue :=
    reducedTwoNucleonPredictionScope.observedTargetValue
  observationToleranceValue := 1 / 10
  truncationAllowanceValue := 1 / 10

/--
Epelbaum-Gloeckle-Meissner v1 pp. 9-15: the unfitted three-D-one target can
agree with observation within a declared allowance, yet that single
successful target does not establish regulator-independent prediction.
-/
theorem egm_realizes_shared_post_calibration_empirical_boundary :
    egmPostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt
        egmPostCalibrationEmpiricalReadout ∧
      egmPostCalibrationEmpiricalReadout.HasEmpiricalAgreementAt ∧
        ¬egmPostCalibrationEmpiricalReadout.HasEmpiricalDisagreementAt ∧
          HasOneSuccessfulPredictionAt reducedTwoNucleonPredictionScope ∧
            ¬HasCutoffIndependentPredictionAt
              reducedTwoNucleonPredictionScope := by
  refine ⟨?_, ?_, ?_,
    one_successful_prediction_does_not_establish_cutoff_independence.1,
      one_successful_prediction_does_not_establish_cutoff_independence.2⟩
  · norm_num [
      PhysicsLogic.Framework.PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      egmPostCalibrationPredictionModel, egmPostCalibrationEmpiricalReadout,
      reducedTwoNucleonPredictionScope]
  · norm_num [
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      egmPostCalibrationEmpiricalReadout, reducedTwoNucleonPredictionScope]
  · norm_num [
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalDisagreementAt,
      PhysicsLogic.Framework.PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
      egmPostCalibrationEmpiricalReadout, reducedTwoNucleonPredictionScope]

end Countermodels

end ChiralTwoNucleonFramework

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999
