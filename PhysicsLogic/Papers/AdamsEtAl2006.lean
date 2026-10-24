import PhysicsLogic.Framework.ForwardAmplitudePositivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Adams et al. 2006

This module parses the central logic of the original arXiv v2 paper
*Causality, Analyticity and an IR Obstruction to UV Completion*.

The paper has two related but distinct arguments. In the infrared, a wrong
sign for selected leading derivative interactions gives superluminal
fluctuations on controlled nontrivial backgrounds and obstructs a
Lorentz-invariant local notion of evolution. In the S-matrix argument, an
infrared-regulated forward amplitude, standard analyticity and crossing,
Froissart-type boundedness, a dispersion relation, and optical-theorem
positivity force the selected low-energy coefficient to be strictly
positive. A wrong-sign effective theory therefore cannot have the standard
local analytic UV completion assumed by the argument.

All amplitude calculations, background calculations, dispersion integrals,
and application-specific assessments remain explicit proposition-valued
hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AdamsEtAl2006

open PhysicsLogic.Framework

universe u

structure AdamsTypes where
  EFT : Type u
  Background : Type u
  Channel : Type u
  Amplitude : Type u
  Coefficient : Type u
  SpectralData : Type u
  Regime : Type u
  Application : Type u

inductive AdamsTheory where
  | standardAnalyticUVCompletion
deriving DecidableEq, Repr

inductive AdamsWorld where
  | lowEnergyScatteringWorld
deriving DecidableEq, Repr

/-- Typed token for the original regulated forward-dispersion derivation. -/
inductive AdamsForwardAmplitudePositivityDerivation where
  | smallMassRegulatorFroissartContourAndOpticalTheorem
deriving DecidableEq, Repr

/-- Paper-local physical objects and proposition-valued relations. -/
structure PaperFramework (T : AdamsTypes) where
  scalarEFT : T.EFT
  controlledBackground : T.Background
  forwardChannel : T.Channel
  forwardAmplitude : T.Amplitude
  regulatedMassSquared : Real
  forwardAmplitudeValueAt : T.Amplitude → Complex → Complex
  leadingDerivativeCoefficient : T.Coefficient
  regulatedSpectralData : T.SpectralData
  controlledEFTRegime : T.Regime
  regulatedDispersiveRegime : T.Regime

  dgpApplication : T.Application
  electroweakChiralApplication : T.Application
  perturbativeStringApplication : T.Application
  gravitationalApplication : T.Application

  effectiveDescriptionValidAt :
    T.EFT → T.Regime → Prop
  localLorentzInvariantLagrangianAt :
    T.EFT → T.Regime → Prop
  shiftSymmetricScalarDescriptionAt :
    T.EFT → T.Regime → Prop
  leadingDerivativeCoefficientAt :
    T.Coefficient → T.EFT → T.Regime → Prop
  coefficientNegativeAt :
    T.Coefficient → T.Regime → Prop
  coefficientPositiveAt :
    T.Coefficient → T.Regime → Prop

  nontrivialTranslationalBackgroundAt :
    T.Background → T.EFT → T.Regime → Prop
  backgroundWithinDerivativeExpansionAt :
    T.Background → T.EFT → T.Regime → Prop
  fluctuationEquationCalculatedAt :
    T.Background → T.Coefficient → T.EFT → T.Regime → Prop
  wrongSignMakesFluctuationsSuperluminalAt :
    T.Background → T.Coefficient → T.EFT → T.Regime → Prop
  noLorentzInvariantCausalOrderingAt :
    T.Background → T.EFT → T.Regime → Prop
  localHamiltonianEvolutionObstructedAt :
    T.Background → T.EFT → T.Regime → Prop

  forwardElasticChannelAt :
    T.Channel → T.EFT → T.Regime → Prop
  amplitudeDescribesChannelAt :
    T.Amplitude → T.Channel → T.EFT → T.Regime → Prop
  coefficientAppearsInLowEnergyForwardAmplitudeAt :
    T.Coefficient → T.Amplitude → T.Channel → T.Regime → Prop
  smallMassInfraredRegulatorIntroducedAt :
    T.Amplitude → T.Channel → T.Regime → Prop
  amplitudeAnalyticOffPhysicalCutsAt :
    T.Amplitude → T.Channel → T.Regime → Prop
  froissartBoundClosesContourAt :
    T.Amplitude → T.Channel → T.Regime → Prop
  contourCalculationGivesWeightedSumRuleAt :
    T.Amplitude → T.Coefficient → T.SpectralData →
      T.Channel → T.Regime → Prop
  opticalTheoremIdentifiesSpectralDataAt :
    T.Amplitude → T.SpectralData → T.Channel → T.Regime → Prop
  totalCrossSectionNonnegativeAt :
    T.SpectralData → T.Channel → T.Regime → Prop
  interactingChannelHasNonzeroCrossSectionAt :
    T.SpectralData → T.Channel → T.Regime → Prop
  weightedCrossSectionIntegralPositiveAt :
    T.SpectralData → T.Channel → T.Regime → Prop

  standardAnalyticUVCompletionAt :
    T.EFT → T.Channel → T.Regime → Prop
  standardCompletionImpliesDispersiveInputsAt :
    T.EFT → T.Channel → T.Regime → Prop
  standardCompletionObstructedAt :
    T.EFT → T.Coefficient → T.Channel → T.Regime → Prop
  infraredModificationOrMacroscopicNonlocalityRequiredAt :
    T.EFT → T.Regime → Prop

  applicationUsesCoefficientAt :
    T.Application → T.Coefficient → T.Regime → Prop
  applicationViolatesStrictPositivityAt :
    T.Application → T.Regime → Prop
  applicationRequiresPositiveQuarticCouplingsAt :
    T.Application → T.Regime → Prop
  applicationSatisfiesForwardPositivityAt :
    T.Application → T.Regime → Prop
  masslessGravitonExchangeLimitsForwardArgumentAt :
    T.Application → T.Regime → Prop
  fermionicAndHigherPointExtensionsRemainOpenAt :
    T.Regime → Prop

  theoryUsesSelectedForwardModelAt :
    AdamsTheory →
      T.Channel → T.Amplitude → T.Coefficient → T.SpectralData →
        T.Regime → Prop
  selectedForwardModelRepresentsWorldAt :
    T.Channel → T.Amplitude → T.Coefficient → T.SpectralData →
      T.Regime → AdamsWorld → Prop
  theoryAcceptsSharedClaimAt :
    AdamsTheory →
      T.Channel → T.Amplitude → T.Coefficient → T.SpectralData →
        T.Regime → ForwardAmplitudePositivityClaim → Prop
  worldRealizesSharedClaimAt :
    AdamsWorld →
      T.Channel → T.Amplitude → T.Coefficient → T.SpectralData →
        T.Regime → ForwardAmplitudePositivityClaim → Prop

namespace PaperFramework

variable {T : AdamsTypes}

/-- The massive forward crossing point `s = 2 m²`. -/
noncomputable def regulatedCrossingPoint
    (framework : PaperFramework T) : Complex :=
  2 * Complex.ofReal framework.regulatedMassSquared

/-- The massive forward reflection `s ↦ 4 m² - s`. -/
noncomputable def regulatedCrossingReflection
    (framework : PaperFramework T) (s : Complex) : Complex :=
  4 * Complex.ofReal framework.regulatedMassSquared - s

theorem regulated_crossing_reflection_is_involutive
    (framework : PaperFramework T) (s : Complex) :
    framework.regulatedCrossingReflection
        (framework.regulatedCrossingReflection s) = s := by
  unfold regulatedCrossingReflection
  ring

/--
The exact regulated crossing statement from the author TeX: after adding a
positive small mass, the selected forward amplitude is even about `2 m²`.
The selected amplitude, channel, and dispersive regime remain part of the
proposition, so the equation cannot be reassigned to a foreign model.
-/
def massiveForwardAmplitudeEvenAboutCrossingPointAt
    (framework : PaperFramework T) (amplitude : T.Amplitude)
    (channel : T.Channel) (regime : T.Regime) : Prop :=
  amplitude = framework.forwardAmplitude ∧
    channel = framework.forwardChannel ∧
      regime = framework.regulatedDispersiveRegime ∧
        0 < framework.regulatedMassSquared ∧
          ∀ s : Complex,
            framework.forwardAmplitudeValueAt amplitude s =
              framework.forwardAmplitudeValueAt amplitude
                (framework.regulatedCrossingReflection s)

theorem massive_forward_crossing_retains_regulator_and_reflection
    (framework : PaperFramework T)
    (crossing :
      framework.massiveForwardAmplitudeEvenAboutCrossingPointAt
        framework.forwardAmplitude framework.forwardChannel
          framework.regulatedDispersiveRegime) :
    0 < framework.regulatedMassSquared ∧
      ∀ s : Complex,
        framework.forwardAmplitudeValueAt framework.forwardAmplitude s =
          framework.forwardAmplitudeValueAt framework.forwardAmplitude
            (framework.regulatedCrossingReflection s) :=
  ⟨crossing.2.2.2.1, crossing.2.2.2.2⟩

def ControlledScalarEFTSetup (framework : PaperFramework T) : Prop :=
  framework.effectiveDescriptionValidAt
      framework.scalarEFT framework.controlledEFTRegime ∧
    framework.localLorentzInvariantLagrangianAt
        framework.scalarEFT framework.controlledEFTRegime ∧
      framework.shiftSymmetricScalarDescriptionAt
          framework.scalarEFT framework.controlledEFTRegime ∧
        framework.leadingDerivativeCoefficientAt
          framework.leadingDerivativeCoefficient framework.scalarEFT
            framework.controlledEFTRegime

def ControlledBackgroundLocalData (framework : PaperFramework T) : Prop :=
  framework.nontrivialTranslationalBackgroundAt
      framework.controlledBackground framework.scalarEFT
        framework.controlledEFTRegime ∧
    framework.backgroundWithinDerivativeExpansionAt
      framework.controlledBackground framework.scalarEFT
        framework.controlledEFTRegime

def ControlledBackgroundSetup (framework : PaperFramework T) : Prop :=
  framework.ControlledScalarEFTSetup ∧
    framework.ControlledBackgroundLocalData

theorem scalar_setup_and_background_local_data_yield_controlled_background_setup
    (framework : PaperFramework T)
    (scalar : framework.ControlledScalarEFTSetup)
    (localData : framework.ControlledBackgroundLocalData) :
    framework.ControlledBackgroundSetup :=
  ⟨scalar, localData⟩

def SuperluminalBackgroundCalculation
    (framework : PaperFramework T) : Prop :=
  framework.ControlledBackgroundSetup →
    framework.coefficientNegativeAt
        framework.leadingDerivativeCoefficient
          framework.controlledEFTRegime →
      framework.fluctuationEquationCalculatedAt
          framework.controlledBackground
            framework.leadingDerivativeCoefficient framework.scalarEFT
              framework.controlledEFTRegime ∧
        framework.wrongSignMakesFluctuationsSuperluminalAt
          framework.controlledBackground
            framework.leadingDerivativeCoefficient framework.scalarEFT
              framework.controlledEFTRegime

def CausalityDiagnosisCalculation
    (framework : PaperFramework T) : Prop :=
  framework.wrongSignMakesFluctuationsSuperluminalAt
      framework.controlledBackground
        framework.leadingDerivativeCoefficient framework.scalarEFT
          framework.controlledEFTRegime →
    framework.noLorentzInvariantCausalOrderingAt
        framework.controlledBackground framework.scalarEFT
          framework.controlledEFTRegime ∧
      framework.localHamiltonianEvolutionObstructedAt
        framework.controlledBackground framework.scalarEFT
          framework.controlledEFTRegime

theorem background_setup_wrong_sign_and_calculation_yield_fluctuation_equation
    (framework : PaperFramework T)
    (setup : framework.ControlledBackgroundSetup)
    (wrongSign :
      framework.coefficientNegativeAt
        framework.leadingDerivativeCoefficient
          framework.controlledEFTRegime)
    (calculation : framework.SuperluminalBackgroundCalculation) :
    framework.fluctuationEquationCalculatedAt
      framework.controlledBackground
        framework.leadingDerivativeCoefficient framework.scalarEFT
          framework.controlledEFTRegime :=
  (calculation setup wrongSign).1

theorem background_setup_wrong_sign_and_calculation_yield_superluminality
    (framework : PaperFramework T)
    (setup : framework.ControlledBackgroundSetup)
    (wrongSign :
      framework.coefficientNegativeAt
        framework.leadingDerivativeCoefficient
          framework.controlledEFTRegime)
    (calculation : framework.SuperluminalBackgroundCalculation) :
    framework.wrongSignMakesFluctuationsSuperluminalAt
      framework.controlledBackground
        framework.leadingDerivativeCoefficient framework.scalarEFT
          framework.controlledEFTRegime :=
  (calculation setup wrongSign).2

theorem superluminality_and_diagnosis_yield_causality_failure
    (framework : PaperFramework T)
    (superluminal :
      framework.wrongSignMakesFluctuationsSuperluminalAt
        framework.controlledBackground
          framework.leadingDerivativeCoefficient framework.scalarEFT
            framework.controlledEFTRegime)
    (diagnosis : framework.CausalityDiagnosisCalculation) :
    framework.noLorentzInvariantCausalOrderingAt
      framework.controlledBackground framework.scalarEFT
        framework.controlledEFTRegime :=
  (diagnosis superluminal).1

theorem superluminality_and_diagnosis_yield_local_evolution_obstruction
    (framework : PaperFramework T)
    (superluminal :
      framework.wrongSignMakesFluctuationsSuperluminalAt
        framework.controlledBackground
          framework.leadingDerivativeCoefficient framework.scalarEFT
            framework.controlledEFTRegime)
    (diagnosis : framework.CausalityDiagnosisCalculation) :
    framework.localHamiltonianEvolutionObstructedAt
      framework.controlledBackground framework.scalarEFT
        framework.controlledEFTRegime :=
  (diagnosis superluminal).2

def EstablishedInfraredPathology
    (framework : PaperFramework T) : Prop :=
  framework.ControlledBackgroundSetup ∧
    framework.coefficientNegativeAt
        framework.leadingDerivativeCoefficient
          framework.controlledEFTRegime ∧
      framework.fluctuationEquationCalculatedAt
          framework.controlledBackground
            framework.leadingDerivativeCoefficient framework.scalarEFT
              framework.controlledEFTRegime ∧
        framework.wrongSignMakesFluctuationsSuperluminalAt
            framework.controlledBackground
              framework.leadingDerivativeCoefficient framework.scalarEFT
                framework.controlledEFTRegime ∧
          framework.noLorentzInvariantCausalOrderingAt
              framework.controlledBackground framework.scalarEFT
                framework.controlledEFTRegime ∧
            framework.localHamiltonianEvolutionObstructedAt
              framework.controlledBackground framework.scalarEFT
                framework.controlledEFTRegime

theorem selected_background_outputs_establish_infrared_pathology
    (framework : PaperFramework T)
    (setup : framework.ControlledBackgroundSetup)
    (wrongSign :
      framework.coefficientNegativeAt
        framework.leadingDerivativeCoefficient
          framework.controlledEFTRegime)
    (equation :
      framework.fluctuationEquationCalculatedAt
        framework.controlledBackground
          framework.leadingDerivativeCoefficient framework.scalarEFT
            framework.controlledEFTRegime)
    (superluminal :
      framework.wrongSignMakesFluctuationsSuperluminalAt
        framework.controlledBackground
          framework.leadingDerivativeCoefficient framework.scalarEFT
            framework.controlledEFTRegime)
    (causality :
      framework.noLorentzInvariantCausalOrderingAt
        framework.controlledBackground framework.scalarEFT
          framework.controlledEFTRegime)
    (evolution :
      framework.localHamiltonianEvolutionObstructedAt
        framework.controlledBackground framework.scalarEFT
          framework.controlledEFTRegime) :
    framework.EstablishedInfraredPathology :=
  ⟨setup, wrongSign, equation, superluminal, causality, evolution⟩

theorem wrong_sign_background_establishes_superluminality_and_causal_obstruction
    (framework : PaperFramework T)
    (setup : framework.ControlledBackgroundSetup)
    (wrongSign :
      framework.coefficientNegativeAt
        framework.leadingDerivativeCoefficient
          framework.controlledEFTRegime)
    (backgroundCalculation : framework.SuperluminalBackgroundCalculation)
    (diagnosis : framework.CausalityDiagnosisCalculation) :
    framework.EstablishedInfraredPathology := by
  rcases backgroundCalculation setup wrongSign with
    ⟨equation, superluminal⟩
  rcases diagnosis superluminal with ⟨noCausality, noLocalEvolution⟩
  exact
    ⟨setup, wrongSign, equation, superluminal,
      noCausality, noLocalEvolution⟩

def RegulatedForwardAmplitudeSetup
    (framework : PaperFramework T) : Prop :=
  framework.effectiveDescriptionValidAt
      framework.scalarEFT framework.regulatedDispersiveRegime ∧
    framework.forwardElasticChannelAt
        framework.forwardChannel framework.scalarEFT
          framework.regulatedDispersiveRegime ∧
      framework.amplitudeDescribesChannelAt
          framework.forwardAmplitude framework.forwardChannel
            framework.scalarEFT framework.regulatedDispersiveRegime ∧
        framework.coefficientAppearsInLowEnergyForwardAmplitudeAt
          framework.leadingDerivativeCoefficient framework.forwardAmplitude
            framework.forwardChannel framework.regulatedDispersiveRegime

def AnalyticDispersionCalculation
    (framework : PaperFramework T) : Prop :=
  framework.RegulatedForwardAmplitudeSetup →
    framework.smallMassInfraredRegulatorIntroducedAt
        framework.forwardAmplitude framework.forwardChannel
          framework.regulatedDispersiveRegime ∧
      framework.massiveForwardAmplitudeEvenAboutCrossingPointAt
          framework.forwardAmplitude framework.forwardChannel
            framework.regulatedDispersiveRegime ∧
        framework.amplitudeAnalyticOffPhysicalCutsAt
            framework.forwardAmplitude framework.forwardChannel
              framework.regulatedDispersiveRegime ∧
          framework.froissartBoundClosesContourAt
              framework.forwardAmplitude framework.forwardChannel
                framework.regulatedDispersiveRegime ∧
            framework.contourCalculationGivesWeightedSumRuleAt
              framework.forwardAmplitude
                framework.leadingDerivativeCoefficient
                  framework.regulatedSpectralData framework.forwardChannel
                    framework.regulatedDispersiveRegime

def OpticalTheoremCalculation
    (framework : PaperFramework T) : Prop :=
  framework.RegulatedForwardAmplitudeSetup →
    framework.opticalTheoremIdentifiesSpectralDataAt
        framework.forwardAmplitude framework.regulatedSpectralData
          framework.forwardChannel framework.regulatedDispersiveRegime ∧
      framework.totalCrossSectionNonnegativeAt
          framework.regulatedSpectralData framework.forwardChannel
            framework.regulatedDispersiveRegime ∧
        framework.interactingChannelHasNonzeroCrossSectionAt
            framework.regulatedSpectralData framework.forwardChannel
              framework.regulatedDispersiveRegime

def PositiveWeightedIntegralCalculation
    (framework : PaperFramework T) : Prop :=
  framework.totalCrossSectionNonnegativeAt
      framework.regulatedSpectralData framework.forwardChannel
        framework.regulatedDispersiveRegime →
    framework.interactingChannelHasNonzeroCrossSectionAt
        framework.regulatedSpectralData framework.forwardChannel
          framework.regulatedDispersiveRegime →
      framework.weightedCrossSectionIntegralPositiveAt
        framework.regulatedSpectralData framework.forwardChannel
          framework.regulatedDispersiveRegime

def SumRuleSignCalculation
    (framework : PaperFramework T) : Prop :=
  framework.contourCalculationGivesWeightedSumRuleAt
      framework.forwardAmplitude framework.leadingDerivativeCoefficient
        framework.regulatedSpectralData framework.forwardChannel
          framework.regulatedDispersiveRegime →
    framework.weightedCrossSectionIntegralPositiveAt
        framework.regulatedSpectralData framework.forwardChannel
          framework.regulatedDispersiveRegime →
      framework.coefficientPositiveAt
        framework.leadingDerivativeCoefficient
          framework.regulatedDispersiveRegime

def EstablishedForwardCoefficientPositivity
    (framework : PaperFramework T) : Prop :=
  framework.RegulatedForwardAmplitudeSetup ∧
    framework.smallMassInfraredRegulatorIntroducedAt
        framework.forwardAmplitude framework.forwardChannel
          framework.regulatedDispersiveRegime ∧
      framework.massiveForwardAmplitudeEvenAboutCrossingPointAt
          framework.forwardAmplitude framework.forwardChannel
            framework.regulatedDispersiveRegime ∧
        framework.amplitudeAnalyticOffPhysicalCutsAt
            framework.forwardAmplitude framework.forwardChannel
              framework.regulatedDispersiveRegime ∧
          framework.froissartBoundClosesContourAt
              framework.forwardAmplitude framework.forwardChannel
                framework.regulatedDispersiveRegime ∧
            framework.contourCalculationGivesWeightedSumRuleAt
                framework.forwardAmplitude
                  framework.leadingDerivativeCoefficient
                    framework.regulatedSpectralData framework.forwardChannel
                      framework.regulatedDispersiveRegime ∧
              framework.opticalTheoremIdentifiesSpectralDataAt
                  framework.forwardAmplitude framework.regulatedSpectralData
                    framework.forwardChannel
                      framework.regulatedDispersiveRegime ∧
                framework.totalCrossSectionNonnegativeAt
                    framework.regulatedSpectralData framework.forwardChannel
                      framework.regulatedDispersiveRegime ∧
                  framework.interactingChannelHasNonzeroCrossSectionAt
                      framework.regulatedSpectralData framework.forwardChannel
                        framework.regulatedDispersiveRegime ∧
                    framework.weightedCrossSectionIntegralPositiveAt
                        framework.regulatedSpectralData
                          framework.forwardChannel
                            framework.regulatedDispersiveRegime ∧
                      framework.coefficientPositiveAt
                        framework.leadingDerivativeCoefficient
                          framework.regulatedDispersiveRegime

theorem regulated_dispersion_and_unitarity_force_strict_coefficient_positivity
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (dispersion : framework.AnalyticDispersionCalculation)
    (optical : framework.OpticalTheoremCalculation)
    (integral : framework.PositiveWeightedIntegralCalculation)
    (sign : framework.SumRuleSignCalculation) :
    framework.EstablishedForwardCoefficientPositivity := by
  rcases dispersion setup with
    ⟨regulated, crossing, analytic, bounded, sumRule⟩
  rcases optical setup with ⟨opticalTheorem, nonnegative, nonzero⟩
  have integralPositive := integral nonnegative nonzero
  have coefficientPositive := sign sumRule integralPositive
  exact
    ⟨setup, regulated, crossing, analytic, bounded, sumRule,
      opticalTheorem, nonnegative, nonzero, integralPositive,
        coefficientPositive⟩

theorem regulated_setup_optical_and_integral_calculations_yield_positive_integral
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (optical : framework.OpticalTheoremCalculation)
    (integral : framework.PositiveWeightedIntegralCalculation) :
    framework.weightedCrossSectionIntegralPositiveAt
      framework.regulatedSpectralData framework.forwardChannel
        framework.regulatedDispersiveRegime := by
  rcases optical setup with ⟨_, nonnegative, nonzero⟩
  exact integral nonnegative nonzero

theorem regulated_dispersion_optical_positive_integral_and_sign_force_positivity
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (dispersion : framework.AnalyticDispersionCalculation)
    (optical : framework.OpticalTheoremCalculation)
    (integralPositive :
      framework.weightedCrossSectionIntegralPositiveAt
        framework.regulatedSpectralData framework.forwardChannel
          framework.regulatedDispersiveRegime)
    (sign : framework.SumRuleSignCalculation) :
    framework.EstablishedForwardCoefficientPositivity := by
  rcases dispersion setup with
    ⟨regulated, crossing, analytic, bounded, sumRule⟩
  rcases optical setup with ⟨opticalTheorem, nonnegative, nonzero⟩
  have coefficientPositive := sign sumRule integralPositive
  exact
    ⟨setup, regulated, crossing, analytic, bounded, sumRule,
      opticalTheorem, nonnegative, nonzero, integralPositive,
        coefficientPositive⟩

/--
Raw source premises for author TeX v2 lines 970-1084. The small-mass-regulated
forward setup, analytic contour, optical theorem, nonzero interacting cross
section, positive weighted integral, and sign calculation remain separate;
no established paper-local or shared positivity endpoint is stored.
-/
def AdamsForwardAmplitudePositivityDerivationObtains
    (framework : PaperFramework T) :
    AdamsForwardAmplitudePositivityDerivation -> Prop
  | .smallMassRegulatorFroissartContourAndOpticalTheorem =>
      framework.RegulatedForwardAmplitudeSetup ∧
        framework.AnalyticDispersionCalculation ∧
          framework.OpticalTheoremCalculation ∧
            framework.PositiveWeightedIntegralCalculation ∧
              framework.SumRuleSignCalculation

def StandardCompletionPositivityPrinciple
    (framework : PaperFramework T) : Prop :=
  framework.standardAnalyticUVCompletionAt
      framework.scalarEFT framework.forwardChannel
        framework.regulatedDispersiveRegime →
    framework.standardCompletionImpliesDispersiveInputsAt
      framework.scalarEFT framework.forwardChannel
        framework.regulatedDispersiveRegime

/--
The selected Wilson coefficient keeps its sign when the paper moves from the
controlled background diagnosis to the mildly infrared-regulated scattering
problem.
-/
def WrongSignRegimeTransport
    (framework : PaperFramework T) : Prop :=
  framework.coefficientNegativeAt
      framework.leadingDerivativeCoefficient
        framework.controlledEFTRegime →
    framework.coefficientNegativeAt
      framework.leadingDerivativeCoefficient
        framework.regulatedDispersiveRegime

def StandardCompletionDispersiveCalculation
    (framework : PaperFramework T) : Prop :=
  framework.standardCompletionImpliesDispersiveInputsAt
      framework.scalarEFT framework.forwardChannel
        framework.regulatedDispersiveRegime →
    framework.coefficientPositiveAt
      framework.leadingDerivativeCoefficient
        framework.regulatedDispersiveRegime

def WrongSignExcludesPositiveSign
    (framework : PaperFramework T) : Prop :=
  framework.coefficientNegativeAt
      framework.leadingDerivativeCoefficient
        framework.regulatedDispersiveRegime →
    framework.coefficientPositiveAt
        framework.leadingDerivativeCoefficient
          framework.regulatedDispersiveRegime →
      False

def UVCompletionObstructionCalculation
    (framework : PaperFramework T) : Prop :=
  (framework.standardAnalyticUVCompletionAt
      framework.scalarEFT framework.forwardChannel
        framework.regulatedDispersiveRegime → False) →
    framework.standardCompletionObstructedAt
      framework.scalarEFT framework.leadingDerivativeCoefficient
        framework.forwardChannel framework.regulatedDispersiveRegime

theorem wrong_sign_obstructs_standard_analytic_uv_completion
    (framework : PaperFramework T)
    (wrongSign :
      framework.coefficientNegativeAt
        framework.leadingDerivativeCoefficient
          framework.regulatedDispersiveRegime)
    (completionPrinciple : framework.StandardCompletionPositivityPrinciple)
    (completionCalculation :
      framework.StandardCompletionDispersiveCalculation)
    (signConflict : framework.WrongSignExcludesPositiveSign)
    (obstructionCalculation :
      framework.UVCompletionObstructionCalculation) :
    framework.standardCompletionObstructedAt
      framework.scalarEFT framework.leadingDerivativeCoefficient
        framework.forwardChannel framework.regulatedDispersiveRegime := by
  apply obstructionCalculation
  intro completion
  have inputs := completionPrinciple completion
  have positive := completionCalculation inputs
  exact signConflict wrongSign positive

def InfraredCompletionAlternativesCalculation
    (framework : PaperFramework T) : Prop :=
  framework.EstablishedInfraredPathology →
    framework.standardCompletionObstructedAt
        framework.scalarEFT framework.leadingDerivativeCoefficient
          framework.forwardChannel framework.regulatedDispersiveRegime →
      framework.infraredModificationOrMacroscopicNonlocalityRequiredAt
        framework.scalarEFT framework.controlledEFTRegime

def ApplicationsAndScopeCalculation
    (framework : PaperFramework T) : Prop :=
  framework.applicationUsesCoefficientAt
      framework.dgpApplication framework.leadingDerivativeCoefficient
        framework.regulatedDispersiveRegime ∧
    framework.applicationViolatesStrictPositivityAt
        framework.dgpApplication framework.regulatedDispersiveRegime ∧
      framework.applicationUsesCoefficientAt
          framework.electroweakChiralApplication
            framework.leadingDerivativeCoefficient
              framework.regulatedDispersiveRegime ∧
        framework.applicationRequiresPositiveQuarticCouplingsAt
            framework.electroweakChiralApplication
              framework.regulatedDispersiveRegime ∧
          framework.applicationSatisfiesForwardPositivityAt
              framework.perturbativeStringApplication
                framework.regulatedDispersiveRegime ∧
            framework.masslessGravitonExchangeLimitsForwardArgumentAt
                framework.gravitationalApplication
                  framework.regulatedDispersiveRegime ∧
              framework.fermionicAndHigherPointExtensionsRemainOpenAt
                framework.regulatedDispersiveRegime

def CompleteScopedResult (framework : PaperFramework T) : Prop :=
  framework.EstablishedInfraredPathology ∧
    framework.EstablishedForwardCoefficientPositivity ∧
      framework.standardCompletionObstructedAt
          framework.scalarEFT framework.leadingDerivativeCoefficient
            framework.forwardChannel framework.regulatedDispersiveRegime ∧
        framework.infraredModificationOrMacroscopicNonlocalityRequiredAt
            framework.scalarEFT framework.controlledEFTRegime ∧
          framework.ApplicationsAndScopeCalculation

theorem central_routes_establish_scoped_ir_and_uv_obstruction
    (framework : PaperFramework T)
    (infrared : framework.EstablishedInfraredPathology)
    (positivity : framework.EstablishedForwardCoefficientPositivity)
    (obstruction :
      framework.standardCompletionObstructedAt
        framework.scalarEFT framework.leadingDerivativeCoefficient
          framework.forwardChannel framework.regulatedDispersiveRegime)
    (alternatives : framework.InfraredCompletionAlternativesCalculation)
    (applications : framework.ApplicationsAndScopeCalculation) :
    framework.CompleteScopedResult :=
  ⟨infrared, positivity, obstruction,
    alternatives infrared obstruction, applications⟩

theorem established_routes_and_scoped_outputs_yield_complete_result
    (framework : PaperFramework T)
    (infrared : framework.EstablishedInfraredPathology)
    (positivity : framework.EstablishedForwardCoefficientPositivity)
    (obstruction :
      framework.standardCompletionObstructedAt
        framework.scalarEFT framework.leadingDerivativeCoefficient
          framework.forwardChannel framework.regulatedDispersiveRegime)
    (alternatives :
      framework.infraredModificationOrMacroscopicNonlocalityRequiredAt
        framework.scalarEFT framework.controlledEFTRegime)
    (applications : framework.ApplicationsAndScopeCalculation) :
    framework.CompleteScopedResult :=
  ⟨infrared, positivity, obstruction, alternatives, applications⟩

def toSharedContext
    (framework : PaperFramework T) :
    ForwardAmplitudePositivityContext
      T.Channel T.Amplitude T.Coefficient T.SpectralData T.Regime where
  selectedChannel := framework.forwardChannel
  selectedAmplitude := framework.forwardAmplitude
  selectedCoefficient := framework.leadingDerivativeCoefficient
  selectedSpectralData := framework.regulatedSpectralData
  selectedRegime := framework.regulatedDispersiveRegime
  validity :=
    { validAt := fun channel regime =>
        channel = framework.forwardChannel ∧
          framework.effectiveDescriptionValidAt
            framework.scalarEFT regime }
  selectedForwardElasticChannelAt := fun channel regime =>
    channel = framework.forwardChannel ∧
      framework.forwardElasticChannelAt
        channel framework.scalarEFT regime
  amplitudeDescribesChannelAt := fun amplitude channel regime =>
    framework.amplitudeDescribesChannelAt
      amplitude channel framework.scalarEFT regime
  lowEnergyCoefficientOfAt := fun coefficient amplitude channel regime =>
    framework.coefficientAppearsInLowEnergyForwardAmplitudeAt
      coefficient amplitude channel regime
  infraredBehaviorControlledAt :=
    framework.smallMassInfraredRegulatorIntroducedAt
  analyticContinuationOffPhysicalCutsAt :=
    framework.amplitudeAnalyticOffPhysicalCutsAt
  crossingControlsOppositeCutsAt :=
    framework.massiveForwardAmplitudeEvenAboutCrossingPointAt
  highEnergyBoundClosesContourAt :=
    framework.froissartBoundClosesContourAt
  dispersionRelationRelatesAt :=
    framework.contourCalculationGivesWeightedSumRuleAt
  opticalTheoremRelatesAt :=
    framework.opticalTheoremIdentifiesSpectralDataAt
  spectralWeightNonnegativeAt :=
    framework.totalCrossSectionNonnegativeAt
  spectralWeightNonzeroAt :=
    framework.interactingChannelHasNonzeroCrossSectionAt
  weightedDispersiveIntegralPositiveAt :=
    framework.weightedCrossSectionIntegralPositiveAt
  selectedCoefficientPositiveAt := fun coefficient _channel regime =>
    framework.coefficientPositiveAt coefficient regime

def sharedModel
    (framework : PaperFramework T) :
    ForwardAmplitudePositivityModel
      T.Channel T.Amplitude T.Coefficient T.SpectralData T.Regime :=
  framework.toSharedContext.selectedModel

theorem forward_amplitude_positivity_model_retains_paper_semantics
    (framework : PaperFramework T) :
    framework.toSharedContext
      |>.SelectedForwardAmplitudePositivitySemanticsAt framework.sharedModel :=
  rfl

theorem regulated_setup_realizes_shared_forward_setup
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup) :
    framework.toSharedContext.SelectedForwardChannelSetupAt
      framework.forwardChannel framework.forwardAmplitude
        framework.leadingDerivativeCoefficient
          framework.regulatedDispersiveRegime := by
  exact
    ⟨⟨rfl, setup.1⟩, ⟨rfl, setup.2.1⟩,
      setup.2.2.1, setup.2.2.2⟩

/--
The shared forward-channel setup retains the regulated EFT validity, elastic
channel, amplitude assignment, and low-energy coefficient assignment used by
Adams et al.'s paper-local dispersion and optical-theorem calculations.
-/
theorem shared_forward_setup_replays_regulated_setup
    (framework : PaperFramework T)
    (sharedSetup :
      framework.toSharedContext.SelectedForwardChannelSetupAt
        framework.forwardChannel framework.forwardAmplitude
          framework.leadingDerivativeCoefficient
            framework.regulatedDispersiveRegime) :
    framework.RegulatedForwardAmplitudeSetup := by
  rcases sharedSetup with
    ⟨⟨_validChannel, valid⟩, ⟨_elasticChannel, elastic⟩,
      amplitude, coefficient⟩
  exact ⟨valid, elastic, amplitude, coefficient⟩

theorem established_forward_coefficient_positivity_realizes_shared_nonvacuous_positivity
    (framework : PaperFramework T)
    (positivity : framework.EstablishedForwardCoefficientPositivity) :
    framework.sharedModel
      |>.NonvacuousForwardAmplitudePositivityAt := by
  rcases positivity with
    ⟨⟨valid, elastic, amplitude, coefficient⟩,
      regulated, crossing, analytic, bounded, sumRule, optical,
      nonnegative, nonzero, integralPositive, coefficientPositive⟩
  exact
    ⟨⟨rfl, valid⟩, ⟨rfl, elastic⟩, amplitude, coefficient,
      regulated, analytic, crossing, bounded, sumRule, optical,
      nonnegative, nonzero, integralPositive, coefficientPositive⟩

theorem paper_calculations_realize_shared_positivity_route
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (dispersion : framework.AnalyticDispersionCalculation)
    (optical : framework.OpticalTheoremCalculation)
    (integral : framework.PositiveWeightedIntegralCalculation)
    (sign : framework.SumRuleSignCalculation) :
    framework.toSharedContext.ForwardAmplitudePositivityRouteApplicableAt
      framework.forwardChannel framework.forwardAmplitude
        framework.leadingDerivativeCoefficient framework.regulatedSpectralData
          framework.regulatedDispersiveRegime := by
  have dispersionResult := dispersion setup
  have opticalResult := optical setup
  have integralPositive := integral opticalResult.2.1 opticalResult.2.2
  have coefficientPositive := sign dispersionResult.2.2.2.2 integralPositive
  exact
    ⟨framework.forward_amplitude_positivity_model_retains_paper_semantics,
      framework.regulated_setup_realizes_shared_forward_setup setup,
      fun _ =>
        ⟨dispersionResult.1, dispersionResult.2.2.1,
          dispersionResult.2.1, dispersionResult.2.2.2.1,
          dispersionResult.2.2.2.2⟩,
      fun _ =>
        ⟨opticalResult.1, opticalResult.2.1, opticalResult.2.2,
          integralPositive⟩,
      fun _ _ => coefficientPositive⟩

theorem paper_calculations_establish_shared_forward_amplitude_positivity
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (dispersion : framework.AnalyticDispersionCalculation)
    (optical : framework.OpticalTheoremCalculation)
    (integral : framework.PositiveWeightedIntegralCalculation)
    (sign : framework.SumRuleSignCalculation) :
    framework.toSharedContext.EstablishedForwardAmplitudePositivityAt
      framework.forwardChannel framework.forwardAmplitude
        framework.leadingDerivativeCoefficient framework.regulatedSpectralData
          framework.regulatedDispersiveRegime := by
  have positivity :=
    framework.regulated_dispersion_and_unitarity_force_strict_coefficient_positivity
      setup dispersion optical integral sign
  exact
    ⟨framework.forward_amplitude_positivity_model_retains_paper_semantics,
      framework
        |>.established_forward_coefficient_positivity_realizes_shared_nonvacuous_positivity
          positivity⟩

/--
The regulated Adams et al. forward channel realizes a structural explanation
of positivity for its selected derivative coefficient only after the complete
analytic, crossing, contour, optical-theorem, nonzero-cross-section, integral,
and sign route is supplied. No superluminality or UV-completion interpretation
is imported into the shared endpoint.
-/
theorem paper_calculations_realize_structural_forward_coefficient_positivity
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (dispersion : framework.AnalyticDispersionCalculation)
    (optical : framework.OpticalTheoremCalculation)
    (integral : framework.PositiveWeightedIntegralCalculation)
    (sign : framework.SumRuleSignCalculation) :
    framework.toSharedContext.DirectStructuralForwardCoefficientPositivityAt
      framework.sharedModel :=
  framework.toSharedContext
    |>.applicable_route_realizes_structural_forward_coefficient_positivity
      framework.forward_amplitude_positivity_model_retains_paper_semantics
      (framework.paper_calculations_realize_shared_positivity_route
        setup dispersion optical integral sign)

/--
The exact Adams et al. regulator/contour/optical-theorem derivation realizes a
source-sensitive explanation of strict coefficient positivity. The theorem
uses the raw contracts and shared applicable route, not either terminal
positivity result.
-/
theorem
    paper_calculations_realize_source_structural_forward_coefficient_positivity
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (dispersion : framework.AnalyticDispersionCalculation)
    (optical : framework.OpticalTheoremCalculation)
    (integral : framework.PositiveWeightedIntegralCalculation)
    (sign : framework.SumRuleSignCalculation) :
    framework.toSharedContext
      |>.SourceStructuralForwardCoefficientPositivityAt
        framework.sharedModel
        .smallMassRegulatorFroissartContourAndOpticalTheorem
        framework.AdamsForwardAmplitudePositivityDerivationObtains := by
  have sourceRealized :
      framework.AdamsForwardAmplitudePositivityDerivationObtains
        .smallMassRegulatorFroissartContourAndOpticalTheorem :=
    ⟨setup, dispersion, optical, integral, sign⟩
  exact
    framework.toSharedContext
      |>.source_derivation_and_applicable_route_realize_source_structural_forward_coefficient_positivity
        .smallMassRegulatorFroissartContourAndOpticalTheorem
        framework.AdamsForwardAmplitudePositivityDerivationObtains
        sourceRealized
        framework.forward_amplitude_positivity_model_retains_paper_semantics
        (framework.paper_calculations_realize_shared_positivity_route
          setup dispersion optical integral sign)

/--
Original author TeX v2 lines 970-1084: the small-mass-regulated forward
channel, Froissart-bounded contour, optical theorem, nonzero total cross
section, weighted integral, and positive quadratic coefficient exhibit one
direct shared forward-amplitude positivity model.
-/
theorem paper_calculations_exhibit_nonvacuous_shared_forward_amplitude_positivity
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (dispersion : framework.AnalyticDispersionCalculation)
    (optical : framework.OpticalTheoremCalculation)
    (integral : framework.PositiveWeightedIntegralCalculation)
    (sign : framework.SumRuleSignCalculation) :
    framework.sharedModel
      |>.NonvacuousForwardAmplitudePositivityAt :=
  framework.established_forward_coefficient_positivity_realizes_shared_nonvacuous_positivity
    (framework.regulated_dispersion_and_unitarity_force_strict_coefficient_positivity
      setup dispersion optical integral sign)

def sharedInterpretation
    (framework : PaperFramework T) :
    ForwardAmplitudePositivityInterpretation
      AdamsTheory AdamsWorld T.Channel T.Amplitude T.Coefficient
        T.SpectralData T.Regime where
  theoryUsesForwardAmplitudeModel := fun theory model =>
    framework.theoryUsesSelectedForwardModelAt
      theory model.channel model.amplitude model.coefficient
        model.spectralData model.regime
  forwardAmplitudeModelRepresentsWorld := fun model world =>
    framework.selectedForwardModelRepresentsWorldAt
      model.channel model.amplitude model.coefficient model.spectralData
        model.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedClaimAt
      theory model.channel model.amplitude model.coefficient
        model.spectralData model.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedClaimAt
      world model.channel model.amplitude model.coefficient
        model.spectralData model.regime claim

/--
Section 4 selects the regulated forward-scattering model and its intended
standard analytic UV interpretation independently of the contour, optical,
spectral, and sign calculations. These model inputs establish grounding
without assuming coefficient positivity.
-/
theorem forward_positivity_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (theoryUse :
      framework.theoryUsesSelectedForwardModelAt
        .standardAnalyticUVCompletion framework.forwardChannel
          framework.forwardAmplitude framework.leadingDerivativeCoefficient
            framework.regulatedSpectralData
              framework.regulatedDispersiveRegime)
    (worldRepresentation :
      framework.selectedForwardModelRepresentsWorldAt
        framework.forwardChannel framework.forwardAmplitude
          framework.leadingDerivativeCoefficient framework.regulatedSpectralData
            framework.regulatedDispersiveRegime .lowEnergyScatteringWorld)
    (theoryTransfer :
      ∀ claim,
        framework.toSharedContext.claimHoldsAt framework.sharedModel claim →
          framework.theoryAcceptsSharedClaimAt
            .standardAnalyticUVCompletion framework.forwardChannel
              framework.forwardAmplitude
                framework.leadingDerivativeCoefficient
                  framework.regulatedSpectralData
                    framework.regulatedDispersiveRegime claim)
    (physicalTransfer :
      ∀ claim,
        framework.toSharedContext.claimHoldsAt framework.sharedModel claim →
          framework.worldRealizesSharedClaimAt
            .lowEnergyScatteringWorld framework.forwardChannel
              framework.forwardAmplitude
                framework.leadingDerivativeCoefficient
                  framework.regulatedSpectralData
                    framework.regulatedDispersiveRegime claim) :
    framework.toSharedContext.TheoryModelGroundingAt
      framework.sharedInterpretation .standardAnalyticUVCompletion
        .lowEnergyScatteringWorld framework.forwardChannel
          framework.forwardAmplitude framework.leadingDerivativeCoefficient
            framework.regulatedSpectralData
              framework.regulatedDispersiveRegime := by
  apply
    framework.toSharedContext
      |>.theory_model_inputs_establish_grounding framework.sharedInterpretation
  · exact
      ⟨framework.forward_amplitude_positivity_model_retains_paper_semantics,
        framework.regulated_setup_realizes_shared_forward_setup setup⟩
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact physicalTransfer

theorem established_paper_positivity_and_model_inputs_establish_grounded_shared_positivity
    (framework : PaperFramework T)
    (setup : framework.RegulatedForwardAmplitudeSetup)
    (established :
      framework.toSharedContext.EstablishedForwardAmplitudePositivityAt
        framework.forwardChannel framework.forwardAmplitude
          framework.leadingDerivativeCoefficient
            framework.regulatedSpectralData
              framework.regulatedDispersiveRegime)
    (theoryUse :
      framework.theoryUsesSelectedForwardModelAt
        .standardAnalyticUVCompletion framework.forwardChannel
          framework.forwardAmplitude framework.leadingDerivativeCoefficient
            framework.regulatedSpectralData
              framework.regulatedDispersiveRegime)
    (worldRepresentation :
      framework.selectedForwardModelRepresentsWorldAt
        framework.forwardChannel framework.forwardAmplitude
          framework.leadingDerivativeCoefficient framework.regulatedSpectralData
            framework.regulatedDispersiveRegime .lowEnergyScatteringWorld)
    (theoryTransfer :
      ∀ claim,
        framework.toSharedContext.claimHoldsAt framework.sharedModel claim →
          framework.theoryAcceptsSharedClaimAt
            .standardAnalyticUVCompletion framework.forwardChannel
              framework.forwardAmplitude
                framework.leadingDerivativeCoefficient
                  framework.regulatedSpectralData
                    framework.regulatedDispersiveRegime claim)
    (physicalTransfer :
      ∀ claim,
        framework.toSharedContext.claimHoldsAt framework.sharedModel claim →
          framework.worldRealizesSharedClaimAt
            .lowEnergyScatteringWorld framework.forwardChannel
              framework.forwardAmplitude
                framework.leadingDerivativeCoefficient
                  framework.regulatedSpectralData
                    framework.regulatedDispersiveRegime claim) :
    framework.toSharedContext
      |>.TheoryModelGroundedForwardAmplitudePositivityAt
        framework.sharedInterpretation .standardAnalyticUVCompletion
          .lowEnergyScatteringWorld framework.forwardChannel
            framework.forwardAmplitude framework.leadingDerivativeCoefficient
              framework.regulatedSpectralData
                framework.regulatedDispersiveRegime :=
  ⟨established,
    framework.forward_positivity_model_inputs_establish_theory_model_grounding
      setup theoryUse worldRepresentation theoryTransfer physicalTransfer⟩

theorem grounded_paper_positivity_transfers_every_shared_claim
    (framework : PaperFramework T)
    (grounded :
      framework.toSharedContext
        |>.TheoryModelGroundedForwardAmplitudePositivityAt
          framework.sharedInterpretation .standardAnalyticUVCompletion
            .lowEnergyScatteringWorld framework.forwardChannel
              framework.forwardAmplitude framework.leadingDerivativeCoefficient
                framework.regulatedSpectralData
                  framework.regulatedDispersiveRegime) :
    ∀ claim : ForwardAmplitudePositivityClaim,
      (framework.toSharedContext.toTheoryModelContext
        framework.sharedInterpretation
        |>.theoryEntails
          (ForwardAmplitudePositivityContext.theoryAt
            AdamsTheory.standardAnalyticUVCompletion framework.sharedModel)
          claim ()) ∧
        (framework.toSharedContext.toTheoryModelContext
          framework.sharedInterpretation
          |>.trueIn
            (ForwardAmplitudePositivityContext.worldAt
              AdamsWorld.lowEnergyScatteringWorld framework.sharedModel)
            claim ()) :=
  framework.toSharedContext
    |>.grounded_positivity_transfers_all_claims_to_theory_and_world
      framework.sharedInterpretation grounded

namespace Countermodels

/-- A function can agree with its reflection at the fixed point while failing
the global massive crossing equation. -/
def crossingPointOnlyAmplitude (s : Complex) : Complex := s

theorem crossing_point_agreement_does_not_supply_crossing_evenness :
    crossingPointOnlyAmplitude 2 =
        crossingPointOnlyAmplitude (4 - 2) ∧
      ¬ ∀ s : Complex,
        crossingPointOnlyAmplitude s =
          crossingPointOnlyAmplitude (4 - s) := by
  constructor
  · unfold crossingPointOnlyAmplitude
    ring
  · intro evenness
    have atZero := evenness 0
    have fourNeZero : (4 : Complex) ≠ 0 := by norm_num
    apply fourNeZero
    simpa [crossingPointOnlyAmplitude] using atZero.symm

/-- Author TeX v2 section 3: a stable trivial vacuum and a controlled
constant-gradient background retain the actual Goldstone fluctuation
equation and its effective-cone velocity. -/
structure ReducedAdamsBackgroundReadout where
  cutoffScaleValue : Real
  vacuumKineticCoefficientValue : Real
  backgroundInvariantValue : Real
  backgroundMomentumProjectionSquaredValue : Real
  leadingDerivativeCoefficientValue : Real
  fluctuationKineticNormValue : Real
  velocitySquaredValue : Real

def HasStableTrivialVacuumAt
    (readout : ReducedAdamsBackgroundReadout) : Prop :=
  0 < readout.cutoffScaleValue /\
    0 < readout.vacuumKineticCoefficientValue

def HasControlledConstantGradientBackgroundAt
    (readout : ReducedAdamsBackgroundReadout) : Prop :=
  0 <= readout.backgroundInvariantValue /\
    readout.backgroundInvariantValue < readout.cutoffScaleValue ^ 4 /\
      0 <= readout.backgroundMomentumProjectionSquaredValue

def HasWrongSignLeadingInteractionAt
    (readout : ReducedAdamsBackgroundReadout) : Prop :=
  readout.leadingDerivativeCoefficientValue < 0

def HasGoldstoneFluctuationEquationAt
    (readout : ReducedAdamsBackgroundReadout) : Prop :=
  readout.fluctuationKineticNormValue +
      4 * (readout.leadingDerivativeCoefficientValue /
        readout.cutoffScaleValue ^ 4) *
          readout.backgroundMomentumProjectionSquaredValue = 0 /\
    readout.velocitySquaredValue =
      1 - 4 * (readout.leadingDerivativeCoefficientValue /
        readout.cutoffScaleValue ^ 4) * readout.backgroundInvariantValue

def HasSuperluminalBackgroundConeAt
    (readout : ReducedAdamsBackgroundReadout) : Prop :=
  1 < readout.velocitySquaredValue

noncomputable def stableVacuumWithSuperluminalBackground :
    ReducedAdamsBackgroundReadout where
  cutoffScaleValue := 1
  vacuumKineticCoefficientValue := 1
  backgroundInvariantValue := 1 / 4
  backgroundMomentumProjectionSquaredValue := 1
  leadingDerivativeCoefficientValue := -(1 / 8)
  fluctuationKineticNormValue := 1 / 2
  velocitySquaredValue := 9 / 8

theorem stable_trivial_vacuum_does_not_exclude_background_superluminality :
    HasStableTrivialVacuumAt stableVacuumWithSuperluminalBackground /\
      HasControlledConstantGradientBackgroundAt
          stableVacuumWithSuperluminalBackground /\
        HasWrongSignLeadingInteractionAt
            stableVacuumWithSuperluminalBackground /\
          HasGoldstoneFluctuationEquationAt
              stableVacuumWithSuperluminalBackground /\
            HasSuperluminalBackgroundConeAt
              stableVacuumWithSuperluminalBackground := by
  norm_num [HasStableTrivialVacuumAt,
    HasControlledConstantGradientBackgroundAt,
    HasWrongSignLeadingInteractionAt, HasGoldstoneFluctuationEquationAt,
    HasSuperluminalBackgroundConeAt, stableVacuumWithSuperluminalBackground]

noncomputable def wrongSignWithoutFluctuationEquation :
    ReducedAdamsBackgroundReadout where
  cutoffScaleValue := 1
  vacuumKineticCoefficientValue := 1
  backgroundInvariantValue := 1 / 4
  backgroundMomentumProjectionSquaredValue := 1
  leadingDerivativeCoefficientValue := -(1 / 8)
  fluctuationKineticNormValue := 0
  velocitySquaredValue := 1

theorem a_wrong_sign_does_not_by_itself_supply_the_background_calculation :
    HasStableTrivialVacuumAt wrongSignWithoutFluctuationEquation /\
      HasControlledConstantGradientBackgroundAt
          wrongSignWithoutFluctuationEquation /\
        HasWrongSignLeadingInteractionAt
            wrongSignWithoutFluctuationEquation /\
          ¬HasGoldstoneFluctuationEquationAt
            wrongSignWithoutFluctuationEquation := by
  norm_num [HasStableTrivialVacuumAt,
    HasControlledConstantGradientBackgroundAt,
    HasWrongSignLeadingInteractionAt, HasGoldstoneFluctuationEquationAt,
    wrongSignWithoutFluctuationEquation]

/-- Author TeX v2 section 4: the regulated forward channel retains the
intermediate scale, both cut endpoints and low-energy poles, the optical
input, and the power-corrected sum-rule output. -/
structure ReducedAdamsForwardReadout where
  massSquaredValue : Real
  intermediateScaleSquaredValue : Real
  cutoffSquaredValue : Real
  crossingPointValue : Real
  positiveCutThresholdValue : Real
  negativeCutEndpointValue : Real
  firstLowEnergyPoleValue : Real
  secondLowEnergyPoleValue : Real
  analyticContinuationResidualValue : Real
  crossingResidualValue : Real
  froissartResidualValue : Real
  sumRuleResidualValue : Real
  opticalTheoremResidualValue : Real
  crossSectionValue : Real
  weightedIntegralValue : Real
  forwardSecondDerivativeValue : Real
  powerSuppressedCorrectionValue : Real

def HasRegulatedForwardSetupAt
    (readout : ReducedAdamsForwardReadout) : Prop :=
  0 < readout.massSquaredValue /\
    readout.massSquaredValue < readout.intermediateScaleSquaredValue /\
      readout.intermediateScaleSquaredValue < readout.cutoffSquaredValue /\
        readout.crossingPointValue = 2 * readout.massSquaredValue /\
          readout.positiveCutThresholdValue = 4 * readout.massSquaredValue /\
            readout.negativeCutEndpointValue = 0 /\
              readout.firstLowEnergyPoleValue = readout.massSquaredValue /\
                readout.secondLowEnergyPoleValue = 3 * readout.massSquaredValue

def HasForwardAnalyticityAt
    (readout : ReducedAdamsForwardReadout) : Prop :=
  readout.analyticContinuationResidualValue = 0 /\
    readout.crossingResidualValue = 0

def HasClosedFroissartContourAt
    (readout : ReducedAdamsForwardReadout) : Prop :=
  readout.froissartResidualValue = 0 /\
    readout.sumRuleResidualValue = 0

def HasNonnegativeOpticalCrossSectionAt
    (readout : ReducedAdamsForwardReadout) : Prop :=
  0 <= readout.crossSectionValue /\
    readout.opticalTheoremResidualValue = 0

def HasStrictPowerCorrectedForwardPositivityAt
    (readout : ReducedAdamsForwardReadout) : Prop :=
  0 < readout.crossSectionValue /\
    0 < readout.weightedIntegralValue /\
      readout.forwardSecondDerivativeValue =
        (4 / Real.pi) * readout.weightedIntegralValue +
          readout.powerSuppressedCorrectionValue

def analyticForwardAmplitudeWithoutInfraredRegulator :
    ReducedAdamsForwardReadout where
  massSquaredValue := 0
  intermediateScaleSquaredValue := 1
  cutoffSquaredValue := 4
  crossingPointValue := 0
  positiveCutThresholdValue := 0
  negativeCutEndpointValue := 0
  firstLowEnergyPoleValue := 0
  secondLowEnergyPoleValue := 0
  analyticContinuationResidualValue := 0
  crossingResidualValue := 0
  froissartResidualValue := 1
  sumRuleResidualValue := 1
  opticalTheoremResidualValue := 0
  crossSectionValue := 0
  weightedIntegralValue := 0
  forwardSecondDerivativeValue := 0
  powerSuppressedCorrectionValue := 0

theorem forward_analyticity_without_an_ir_regulator_need_not_close_the_argument :
    HasForwardAnalyticityAt
        analyticForwardAmplitudeWithoutInfraredRegulator /\
      ¬HasRegulatedForwardSetupAt
          analyticForwardAmplitudeWithoutInfraredRegulator /\
        ¬HasClosedFroissartContourAt
          analyticForwardAmplitudeWithoutInfraredRegulator := by
  norm_num [HasForwardAnalyticityAt, HasRegulatedForwardSetupAt,
    HasClosedFroissartContourAt,
    analyticForwardAmplitudeWithoutInfraredRegulator]

def regulatedForwardChannelWithoutInteraction :
    ReducedAdamsForwardReadout where
  massSquaredValue := 1
  intermediateScaleSquaredValue := 2
  cutoffSquaredValue := 4
  crossingPointValue := 2
  positiveCutThresholdValue := 4
  negativeCutEndpointValue := 0
  firstLowEnergyPoleValue := 1
  secondLowEnergyPoleValue := 3
  analyticContinuationResidualValue := 0
  crossingResidualValue := 0
  froissartResidualValue := 0
  sumRuleResidualValue := 0
  opticalTheoremResidualValue := 0
  crossSectionValue := 0
  weightedIntegralValue := 0
  forwardSecondDerivativeValue := 0
  powerSuppressedCorrectionValue := 0

theorem nonnegative_cross_sections_without_interaction_do_not_give_strictness :
    HasRegulatedForwardSetupAt
        regulatedForwardChannelWithoutInteraction /\
      HasForwardAnalyticityAt
          regulatedForwardChannelWithoutInteraction /\
        HasClosedFroissartContourAt
            regulatedForwardChannelWithoutInteraction /\
          HasNonnegativeOpticalCrossSectionAt
              regulatedForwardChannelWithoutInteraction /\
            ¬HasStrictPowerCorrectedForwardPositivityAt
              regulatedForwardChannelWithoutInteraction := by
  norm_num [HasRegulatedForwardSetupAt, HasForwardAnalyticityAt,
    HasClosedFroissartContourAt, HasNonnegativeOpticalCrossSectionAt,
    HasStrictPowerCorrectedForwardPositivityAt,
    regulatedForwardChannelWithoutInteraction]

/-- Author TeX v2 section 8: massless one-graviton exchange contributes the
forward pole `G_N s^2/t`, so the non-gravitational result cannot by itself
control the gravitational forward limit. -/
structure ReducedAdamsGravityReadout where
  newtonConstantValue : Real
  centerOfMassEnergySquaredValue : Real
  momentumTransferValue : Real
  gravitonExchangeValue : Real
  nonGravitationalForwardResultResidualValue : Real
  gravitationalExtensionResidualValue : Real

def HasNonGravitationalForwardResultAt
    (readout : ReducedAdamsGravityReadout) : Prop :=
  readout.nonGravitationalForwardResultResidualValue = 0

def HasMasslessGravitonForwardPoleAt
    (readout : ReducedAdamsGravityReadout) : Prop :=
  0 < readout.newtonConstantValue /\
    0 < readout.centerOfMassEnergySquaredValue /\
      readout.momentumTransferValue ≠ 0 /\
        readout.gravitonExchangeValue =
          readout.newtonConstantValue *
            readout.centerOfMassEnergySquaredValue ^ 2 /
              readout.momentumTransferValue

def HasGravitationalForwardExtensionAt
    (readout : ReducedAdamsGravityReadout) : Prop :=
  readout.gravitationalExtensionResidualValue = 0

noncomputable def nonGravitationalResultWithMasslessGravitonPole :
    ReducedAdamsGravityReadout where
  newtonConstantValue := 1
  centerOfMassEnergySquaredValue := 2
  momentumTransferValue := -1
  gravitonExchangeValue := -4
  nonGravitationalForwardResultResidualValue := 0
  gravitationalExtensionResidualValue := 1

theorem the_non_gravitational_forward_argument_does_not_cover_massless_gravity :
    HasNonGravitationalForwardResultAt
        nonGravitationalResultWithMasslessGravitonPole /\
      HasMasslessGravitonForwardPoleAt
          nonGravitationalResultWithMasslessGravitonPole /\
        ¬HasGravitationalForwardExtensionAt
          nonGravitationalResultWithMasslessGravitonPole := by
  norm_num [HasNonGravitationalForwardResultAt,
    HasMasslessGravitonForwardPoleAt, HasGravitationalForwardExtensionAt,
    nonGravitationalResultWithMasslessGravitonPole]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.AdamsEtAl2006
