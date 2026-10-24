import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formal Logic of the Komargodski-Schwimmer 2011 a-Theorem

This module parses the logical structure of the original arXiv v1 paper.
Effective-action calculations, analyticity, dispersion relations, and optical
theorem positivity remain explicit hypotheses with exact logical outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KomargodskiSchwimmer2011

universe u v

inductive FixedPoint where
  | ultraviolet
  | infrared
deriving DecidableEq, Repr

inductive AnomalyKind where
  | eulerA
  | weylC
deriving DecidableEq, Repr

inductive FlowOrigin where
  | moduliSpace
  | relevantDeformation
  | freeMassiveScalar
deriving DecidableEq, Repr

inductive Description where
  | originalMatterFlow
  | compensatedMatterTheory
  | dilatonSpectator
  | ultravioletCFTWithDilaton
  | infraredCFTWithDilaton
deriving DecidableEq, Repr

/-- Sources of the normalized four-dilaton `s^2` coefficient. -/
inductive FourDerivativeSource where
  | invariantTerms
  | eulerAnomaly
  | weylAnomaly
  | schemeContactTerm
deriving DecidableEq, Repr

/--
Numerical and functional data displayed in Appendix B for the compensated free
massive scalar. The structure stores no claim that the loop calculation is
correct.
-/
structure FreeScalarOneLoopData where
  mass : Real
  compensatedMassSquared : Real → Real
  fluctuationSource : Real → Real
  twoSourceP4IntegralCoefficient : Real
  jBoxSquaredCoefficient : Real
  fourDerivativeEffectiveCoefficient : Real
  branchCutThreshold : Real

noncomputable def freeScalarEulerAnomaly : Real :=
  1 / (5760 * Real.pi ^ 2)

noncomputable def freeScalarFourDerivativeCoefficient : Real :=
  1 / (2880 * Real.pi ^ 2)

theorem free_scalar_euler_anomaly_positive :
    0 < freeScalarEulerAnomaly := by
  unfold freeScalarEulerAnomaly
  positivity

theorem free_scalar_four_derivative_coefficient_matches_anomaly :
    freeScalarFourDerivativeCoefficient =
      2 * freeScalarEulerAnomaly := by
  unfold freeScalarFourDerivativeCoefficient freeScalarEulerAnomaly
  field_simp [Real.pi_ne_zero]
  ring

/--
Paper-local data for one RG flow and its spectator-dilaton description.
Relation-valued fields describe physical constructions and regimes; no field
contains a proof of the a-theorem conclusion.
-/
structure RGFlowFramework (Scale : Type u) (Mass : Type v) where
  origin : FlowOrigin
  anomaly : FixedPoint → AnomalyKind → Real
  decayConstant : Real

  normalizedForwardCoefficient : Real
  forwardS2Coefficient : Real
  contribution : FourDerivativeSource → Real
  forwardAmplitude : Complex → Complex
  forwardAmplitudeRemainder : Complex → Complex
  fourthOrderAtOrigin : (Complex → Complex) → Prop
  imaginaryForwardAmplitude : Real → Real
  totalCrossSection : Real → Real
  positiveEnergyIntegral : (Real → Real) → Real

  ultravioletScale : Scale
  infraredScale : Scale
  runningA : Scale → Real
  positiveEnergyTailIntegral : Scale → (Real → Real) → Real
  scaleAbove : Scale → Scale → Prop

  unitaryEvolutionBetween : FixedPoint → FixedPoint → Prop
  nontrivialEvolutionBetween : FixedPoint → FixedPoint → Prop
  analyticOnPhysicalSheet : (Complex → Complex) → Prop
  dispersionIntegralConvergesFor : (Real → Real) → Prop
  massValue : Mass → Real
  compensatorVEV : Real
  compensatedMassValue : Mass → Real → Real
  matterDynamicsRecoveredBetween : Description → Description → Prop
  operatorialAnomalyAbsent : Description → Prop
  weaklyCoupled : Description → Description → Prop
  effectiveDescriptionAt : FixedPoint → Description → Prop
  conformalSymmetryIsSpontaneouslyBrokenIn : Description → Prop
  containsMasslessNambuGoldstoneDilaton : Description → Prop
  totalAnomalyMatched : AnomalyKind → Prop
  physicalCosmologicalConstant : Real

  gradientFlowQuestionOpenFor : FlowOrigin → Prop
  cardyIntermediateScaleQuestionOpenFor : FlowOrigin → Prop
  correlatorOnlyProofQuestionOpenFor : FlowOrigin → Prop
  oddDimensionalAnalogueQuestionOpenIn : Nat → Prop

namespace FreeScalarOneLoopData

def PositiveMass (data : FreeScalarOneLoopData) : Prop :=
  0 < data.mass

/-- The Appendix B replacement `M² ↦ M² Ω²`. -/
def HasCompensatedMassCoupling
    (data : FreeScalarOneLoopData) : Prop :=
  ∀ omega,
    data.compensatedMassSquared omega =
      data.mass ^ 2 * omega ^ 2

/-- With `Ω = 1-φ`, the scalar couples through `J = 1/2 φ²-φ`. -/
def HasPaperFluctuationSource
    (data : FreeScalarOneLoopData) : Prop :=
  ∀ fluctuation,
    data.fluctuationSource fluctuation =
      (1 / 2 : Real) * fluctuation ^ 2 - fluctuation

/--
Exact displayed outputs of the deferred one-loop momentum expansion in
Appendix B, including eqs. (B.6)-(B.8).
-/
def HasPaperOneLoopCoefficients
    (data : FreeScalarOneLoopData) : Prop :=
  data.twoSourceP4IntegralCoefficient = Real.pi ^ 2 / 60 ∧
    data.jBoxSquaredCoefficient =
      Real.pi ^ 2 / (60 * (2 * Real.pi) ^ 4) ∧
    data.fourDerivativeEffectiveCoefficient =
      freeScalarFourDerivativeCoefficient

/-- The scalar-pair branch cut begins at `s = 4 M²`. -/
def HasPairProductionThreshold
    (data : FreeScalarOneLoopData) : Prop :=
  data.branchCutThreshold = 4 * data.mass ^ 2

end FreeScalarOneLoopData

namespace RGFlowFramework

variable {Scale : Type u} {Mass : Type v}

def AUV (flow : RGFlowFramework Scale Mass) : Real :=
  flow.anomaly .ultraviolet .eulerA

def AIR (flow : RGFlowFramework Scale Mass) : Real :=
  flow.anomaly .infrared .eulerA

def AnomalyDifference (flow : RGFlowFramework Scale Mass) : Real :=
  flow.AUV - flow.AIR

def IsUnitary (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.unitaryEvolutionBetween .ultraviolet .infrared

def IsNontrivial (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.nontrivialEvolutionBetween .ultraviolet .infrared

def ForwardAmplitudeImaginaryPartMatches
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy : Real,
    (flow.forwardAmplitude (energy : Complex)).im =
      flow.imaginaryForwardAmplitude energy

def ForwardAmplitudeIsCrossingSymmetric
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy : Complex,
    flow.forwardAmplitude (-energy) =
      flow.forwardAmplitude energy

def HasDispersiveAssumptions
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.analyticOnPhysicalSheet flow.forwardAmplitude ∧
    flow.ForwardAmplitudeIsCrossingSymmetric ∧
      flow.ForwardAmplitudeImaginaryPartMatches ∧
        flow.dispersionIntegralConvergesFor
          flow.imaginaryForwardAmplitude

def IsWeakSpectatorLimit
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.weaklyCoupled .dilatonSpectator .originalMatterFlow

def BrokenConformalSymmetryDilatonSetup
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.conformalSymmetryIsSpontaneouslyBrokenIn
      .ultravioletCFTWithDilaton ∧
    flow.containsMasslessNambuGoldstoneDilaton
      .ultravioletCFTWithDilaton

theorem broken_conformal_setup_exposes_physical_content
    (flow : RGFlowFramework Scale Mass)
    (setup : flow.BrokenConformalSymmetryDilatonSetup) :
    flow.conformalSymmetryIsSpontaneouslyBrokenIn
        .ultravioletCFTWithDilaton ∧
      flow.containsMasslessNambuGoldstoneDilaton
        .ultravioletCFTWithDilaton :=
  setup

def PhysicalCosmologicalConstantIsTunedAway
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.physicalCosmologicalConstant = 0

theorem dispersive_assumptions_expose_physical_inputs
    (flow : RGFlowFramework Scale Mass)
    (assumptions : flow.HasDispersiveAssumptions) :
    flow.analyticOnPhysicalSheet flow.forwardAmplitude ∧
      (∀ energy,
        flow.forwardAmplitude (-energy) =
          flow.forwardAmplitude energy) ∧
      (∀ energy : Real,
        (flow.forwardAmplitude energy).im =
          flow.imaginaryForwardAmplitude energy) ∧
      flow.dispersionIntegralConvergesFor
        flow.imaginaryForwardAmplitude :=
  assumptions

noncomputable def ImaginaryDispersionIntegrand
    (flow : RGFlowFramework Scale Mass) (energy : Real) : Real :=
  flow.imaginaryForwardAmplitude energy / energy ^ 3

noncomputable def CrossSectionDispersionIntegrand
    (flow : RGFlowFramework Scale Mass) (energy : Real) : Real :=
  flow.totalCrossSection energy / energy ^ 2

noncomputable def WeightedImaginaryIntegralValue
    (flow : RGFlowFramework Scale Mass) : Real :=
  flow.positiveEnergyIntegral flow.ImaginaryDispersionIntegrand

noncomputable def WeightedCrossSectionIntegralValue
    (flow : RGFlowFramework Scale Mass) : Real :=
  flow.positiveEnergyIntegral flow.CrossSectionDispersionIntegrand

noncomputable def TailCrossSectionIntegralValue
    (flow : RGFlowFramework Scale Mass) (scale : Scale) : Real :=
  flow.positiveEnergyTailIntegral
    scale flow.CrossSectionDispersionIntegrand

def PositiveDecayConstant
    (flow : RGFlowFramework Scale Mass) : Prop :=
  0 < flow.decayConstant

/-- The section 4 replacement of every relevant scale by `M_i Omega`. -/
def MassesUseCompensatorReplacement
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ mass omega,
    flow.compensatedMassValue mass omega =
      flow.massValue mass * omega

/-- The conformal compensator is expanded around `<Omega> = 1`. -/
def CompensatorHasUnitVEV
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.compensatorVEV = 1

def CompensatedMassesRecoverOriginalAtVEV
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ mass,
    flow.compensatedMassValue mass flow.compensatorVEV =
      flow.massValue mass

theorem compensated_mass_values_recover_original_at_unit_vev
    (flow : RGFlowFramework Scale Mass)
    (replacement : flow.MassesUseCompensatorReplacement)
    (unitVEV : flow.CompensatorHasUnitVEV) :
    flow.CompensatedMassesRecoverOriginalAtVEV := by
  intro mass
  rw [replacement mass flow.compensatorVEV, unitVEV]
  ring

noncomputable def DispersivePrefactor
    (flow : RGFlowFramework Scale Mass) : Real :=
  flow.decayConstant ^ 4 / Real.pi

/-- On-shell invariant four-derivative terms do not affect the `s^2` amplitude. -/
def InvariantTermsAreOnShellTrivial
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.contribution .invariantTerms = 0

/-- Total `a`-anomaly matching fixes the Euler-anomaly contribution. -/
def EulerAnomalyMatchingFixesContribution
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.totalAnomalyMatched .eulerA ∧
    flow.contribution .eulerAnomaly = flow.AnomalyDifference

/-- The `c`-anomaly has no flat-space four-dilaton `s^2` contribution. -/
def WeylAnomalyDropsOut
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.contribution .weylAnomaly = 0

/-- The scheme-dependent `b'` contact term does not affect this S-matrix. -/
def SchemeContactTermDropsOut
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.contribution .schemeContactTerm = 0

/-- The normalized forward coefficient is the sum of all four sources. -/
def ForwardCoefficientDecomposition
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.normalizedForwardCoefficient =
    flow.contribution .invariantTerms +
      flow.contribution .eulerAnomaly +
        flow.contribution .weylAnomaly +
          flow.contribution .schemeContactTerm

/--
The physical forward amplitude is
`A(s) = forwardS2Coefficient * s^2 + O(s^4)`. This equation records the
normalization relating that coefficient to the effective-action coefficient.
-/
def ForwardAmplitudeNormalization
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.decayConstant ^ 4 * flow.forwardS2Coefficient =
    2 * flow.normalizedForwardCoefficient

/-!
The order-four remainder is kept as an explicit paper-local predicate rather
than proved analytically. The displayed equality ties the coefficient used in
the anomaly argument to the actual complex amplitude entering the contour.
-/
def ForwardAmplitudeHasPaperLowEnergyExpansion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.fourthOrderAtOrigin flow.forwardAmplitudeRemainder ∧
    ∀ energy : Complex,
      flow.forwardAmplitude energy =
        (flow.forwardS2Coefficient : Complex) * energy ^ 2 +
          flow.forwardAmplitudeRemainder energy

def ForwardAmplitudeData
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ForwardAmplitudeHasPaperLowEnergyExpansion ∧
    flow.ForwardAmplitudeNormalization

/-- Exact outputs of the low-energy dilaton theorem, including eq. (3.4). -/
def DilatonLowEnergyTheorem
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ForwardAmplitudeHasPaperLowEnergyExpansion ∧
    flow.normalizedForwardCoefficient = flow.AnomalyDifference ∧
      flow.decayConstant ^ 4 * flow.forwardS2Coefficient =
        2 * flow.AnomalyDifference

def DilatonLowEnergyData
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.InvariantTermsAreOnShellTrivial ∧
    flow.EulerAnomalyMatchingFixesContribution ∧
      flow.WeylAnomalyDropsOut ∧
        flow.SchemeContactTermDropsOut ∧
          flow.ForwardCoefficientDecomposition ∧
            flow.ForwardAmplitudeData

theorem low_energy_theorem_from_anomaly_data
    (flow : RGFlowFramework Scale Mass)
    (data : flow.DilatonLowEnergyData) :
    flow.DilatonLowEnergyTheorem := by
  rcases data with
    ⟨invariant, ⟨_, euler⟩, weyl, contact,
      decomposition, expansion, normalization⟩
  unfold InvariantTermsAreOnShellTrivial at invariant
  unfold WeylAnomalyDropsOut at weyl
  unfold SchemeContactTermDropsOut at contact
  unfold ForwardCoefficientDecomposition at decomposition
  have normalized :
      flow.normalizedForwardCoefficient = flow.AnomalyDifference := by
    linarith
  exact ⟨expansion, normalized, by
    unfold ForwardAmplitudeNormalization at normalization
    linarith⟩

theorem low_energy_theorem_from_components
    (flow : RGFlowFramework Scale Mass)
    (invariant : flow.InvariantTermsAreOnShellTrivial)
    (euler : flow.EulerAnomalyMatchingFixesContribution)
    (weyl : flow.WeylAnomalyDropsOut)
    (contact : flow.SchemeContactTermDropsOut)
    (decomposition : flow.ForwardCoefficientDecomposition)
    (amplitudeData : flow.ForwardAmplitudeData) :
    flow.DilatonLowEnergyTheorem :=
  flow.low_energy_theorem_from_anomaly_data
    ⟨invariant, euler, weyl, contact, decomposition, amplitudeData⟩

theorem low_energy_theorem_exposes_actual_forward_amplitude
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem) :
    flow.ForwardAmplitudeHasPaperLowEnergyExpansion :=
  lowEnergy.1

/-- The optical theorem relation `Im A(s) = s σ(s)` for physical `s > 0`. -/
def OpticalTheorem
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy,
    0 < energy →
      flow.imaginaryForwardAmplitude energy =
        energy * flow.totalCrossSection energy

theorem optical_theorem_identifies_dispersion_integrands
    (flow : RGFlowFramework Scale Mass)
    (optical : flow.OpticalTheorem)
    (energy : Real)
    (positiveEnergy : 0 < energy) :
    flow.ImaginaryDispersionIntegrand energy =
      flow.CrossSectionDispersionIntegrand energy := by
  unfold ImaginaryDispersionIntegrand CrossSectionDispersionIntegrand
  rw [optical energy positiveEnergy]
  field_simp [ne_of_gt positiveEnergy]

/-- Pointwise nonnegativity of the total dilaton cross section. -/
def CrossSectionNonnegative
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy,
    0 < energy →
      0 ≤ flow.totalCrossSection energy

/-- A nontrivial flow has at least one nonzero dilaton scattering channel. -/
def NonzeroDilatonScattering
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∃ lower upper,
    0 < lower ∧ lower < upper ∧
      ∀ energy,
        lower < energy →
          energy < upper →
            0 < flow.totalCrossSection energy

def NontrivialPositiveCrossSection
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.CrossSectionNonnegative ∧ flow.NonzeroDilatonScattering

/-- Imported optical-theorem output of unitarity. -/
def UnitarityCrossSectionPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.IsUnitary →
    flow.OpticalTheorem ∧ flow.CrossSectionNonnegative

/-- Imported statement that a nontrivial unitary flow scatters dilatons. -/
def NontrivialScatteringPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.IsUnitary →
    flow.IsNontrivial →
      flow.NonzeroDilatonScattering

theorem cross_section_data_from_unitarity_and_nontriviality
    (flow : RGFlowFramework Scale Mass)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple) :
    flow.OpticalTheorem ∧ flow.NontrivialPositiveCrossSection := by
  rcases unitarityPrinciple unitary with ⟨optical, nonnegative⟩
  exact
    ⟨optical,
      ⟨nonnegative, scatteringPrinciple unitary nontrivial⟩⟩

/-- The contour computation before using the optical theorem. -/
def ContourDispersionCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.DilatonLowEnergyTheorem →
      flow.HasDispersiveAssumptions →
      flow.AnomalyDifference =
        flow.DispersivePrefactor * flow.WeightedImaginaryIntegralValue

/-- Imported conversion of the weighted discontinuity integral using `Im A=sσ`. -/
def OpticalTheoremIntegralConversion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.OpticalTheorem →
    flow.WeightedImaginaryIntegralValue =
      flow.WeightedCrossSectionIntegralValue

/-- Imported positivity output for the weighted integral of `σ(s)/s^2`. -/
def PositiveCrossSectionIntegralCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.NontrivialPositiveCrossSection →
    0 < flow.WeightedCrossSectionIntegralValue

/-- The paper's exact cross-section sum rule, eqs. (3.6) and (4.8). -/
def DispersionSumRule
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.AnomalyDifference =
    flow.DispersivePrefactor * flow.WeightedCrossSectionIntegralValue

/-- The weighted cross-section integral is strictly positive. -/
def PositiveDispersiveIntegral
    (flow : RGFlowFramework Scale Mass) : Prop :=
  0 < flow.WeightedCrossSectionIntegralValue

theorem cross_section_sum_rule_from_contour_and_optical_theorem
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (assumptions : flow.HasDispersiveAssumptions)
    (optical : flow.OpticalTheorem)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion) :
    flow.DispersionSumRule := by
  unfold DispersionSumRule
  rw [contour lowEnergy assumptions, conversion optical]

theorem positive_dispersive_integral_from_cross_section
    (flow : RGFlowFramework Scale Mass)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (calculation : flow.PositiveCrossSectionIntegralCalculation) :
    flow.PositiveDispersiveIntegral :=
  calculation crossSection

def ATheoremConclusion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.AIR < flow.AUV

theorem a_theorem_from_positive_sum_rule
    (flow : RGFlowFramework Scale Mass)
    (sumRule : flow.DispersionSumRule)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (positive : flow.PositiveDispersiveIntegral) :
    flow.ATheoremConclusion := by
  have prefactorPositive : 0 < flow.DispersivePrefactor := by
    unfold DispersivePrefactor PositiveDecayConstant at *
    exact div_pos (pow_pos positiveDecayConstant 4) Real.pi_pos
  unfold DispersionSumRule AnomalyDifference AUV AIR at sumRule
  unfold PositiveDispersiveIntegral at positive
  unfold ATheoremConclusion AUV AIR
  nlinarith

theorem a_theorem_from_dilaton_dispersion
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.ATheoremConclusion := by
  rcases flow.cross_section_data_from_unitarity_and_nontriviality
      unitary nontrivial unitarityPrinciple scatteringPrinciple with
    ⟨optical, crossSection⟩
  have sumRule :=
    flow.cross_section_sum_rule_from_contour_and_optical_theorem
      lowEnergy dispersiveAssumptions optical contour conversion
  have positive :=
    flow.positive_dispersive_integral_from_cross_section
      crossSection integralPositivity
  exact flow.a_theorem_from_positive_sum_rule
    sumRule positiveDecayConstant positive

/-- The running function has the fixed-point anomaly values as endpoints. -/
def RunningAInterpolates
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.runningA flow.ultravioletScale = flow.AUV ∧
    flow.runningA flow.infraredScale = flow.AIR

/-- Along decreasing energy, the running `a` does not increase. -/
def RunningADecreases
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ high low,
    flow.scaleAbove high low →
      flow.runningA low ≤ flow.runningA high

def MonotoneAFunction
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.RunningAInterpolates ∧ flow.RunningADecreases

/-- Equation (3.7)/(4.9) defining the running quantity from a tail integral. -/
def RunningAFromCrossSectionTail
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ scale,
    flow.runningA scale =
      flow.AUV -
        flow.DispersivePrefactor *
          flow.TailCrossSectionIntegralValue scale

/-- Exact endpoint values of the tail integral. -/
def CrossSectionTailEndpoints
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.TailCrossSectionIntegralValue flow.ultravioletScale = 0 ∧
    flow.TailCrossSectionIntegralValue flow.infraredScale =
      flow.WeightedCrossSectionIntegralValue

/-- Lower RG scales include a larger nonnegative part of the spectral tail. -/
def CrossSectionTailNesting
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ high low,
    flow.scaleAbove high low →
      flow.TailCrossSectionIntegralValue high ≤
        flow.TailCrossSectionIntegralValue low

def CrossSectionTailEndpointCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.DispersionSumRule →
    flow.RunningAFromCrossSectionTail →
      flow.CrossSectionTailEndpoints

def CrossSectionTailNestingCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.NontrivialPositiveCrossSection →
    flow.RunningAFromCrossSectionTail →
      flow.CrossSectionTailNesting

def DispersiveRunningFunctionData
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.RunningAFromCrossSectionTail ∧
    flow.CrossSectionTailEndpoints ∧
      flow.CrossSectionTailNesting

theorem monotone_interpolating_function_from_dispersion
    (flow : RGFlowFramework Scale Mass)
    (sumRule : flow.DispersionSumRule)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (runningData : flow.DispersiveRunningFunctionData) :
    flow.MonotoneAFunction := by
  rcases runningData with ⟨formula, endpoints, nesting⟩
  have prefactorPositive : 0 < flow.DispersivePrefactor := by
    unfold DispersivePrefactor PositiveDecayConstant at *
    exact div_pos (pow_pos positiveDecayConstant 4) Real.pi_pos
  constructor
  · constructor
    · rw [formula flow.ultravioletScale, endpoints.1]
      simp
    · rw [formula flow.infraredScale, endpoints.2]
      unfold DispersionSumRule AnomalyDifference at sumRule
      linarith
  · intro high low above
    rw [formula high, formula low]
    have nested := nesting high low above
    nlinarith

/-- Section 3 setup: conformal symmetry is broken on a moduli-space vacuum. -/
def ModuliSpaceFlowSetup
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.origin = .moduliSpace ∧
    flow.BrokenConformalSymmetryDilatonSetup ∧
      flow.effectiveDescriptionAt
        .ultraviolet .ultravioletCFTWithDilaton ∧
      flow.effectiveDescriptionAt
        .infrared .infraredCFTWithDilaton ∧
      flow.totalAnomalyMatched .eulerA

/-- Anomaly matching on the moduli space supplies the section 2 data. -/
def ModuliAnomalyMatchingPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ModuliSpaceFlowSetup →
    flow.DilatonLowEnergyData

theorem moduli_space_flow_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (setup : flow.ModuliSpaceFlowSetup)
    (matching : flow.ModuliAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.ATheoremConclusion := by
  have lowEnergy :=
    flow.low_energy_theorem_from_anomaly_data (matching setup)
  exact flow.a_theorem_from_dilaton_dispersion
    lowEnergy dispersiveAssumptions positiveDecayConstant unitary
      nontrivial unitarityPrinciple scatteringPrinciple contour
        conversion integralPositivity

/--
Section 4 compensator construction for an explicitly broken massive flow.
-/
def GeneralCompensatorConstruction
    (flow : RGFlowFramework Scale Mass) : Prop :=
    flow.origin = .relevantDeformation ∧
    flow.MassesUseCompensatorReplacement ∧
    flow.CompensatorHasUnitVEV ∧
    flow.matterDynamicsRecoveredBetween
      .compensatedMatterTheory .originalMatterFlow ∧
    flow.operatorialAnomalyAbsent .compensatedMatterTheory ∧
    flow.IsWeakSpectatorLimit ∧
    flow.effectiveDescriptionAt
      .ultraviolet .ultravioletCFTWithDilaton ∧
    flow.effectiveDescriptionAt
      .infrared .infraredCFTWithDilaton ∧
    flow.PhysicalCosmologicalConstantIsTunedAway

theorem moduli_and_general_flow_setups_have_distinct_origins
    (moduliFlow generalFlow : RGFlowFramework Scale Mass)
    (moduliSetup : moduliFlow.ModuliSpaceFlowSetup)
    (generalSetup : generalFlow.GeneralCompensatorConstruction) :
    moduliFlow.origin = .moduliSpace ∧
      generalFlow.origin = .relevantDeformation ∧
      moduliFlow.origin ≠ generalFlow.origin := by
  refine ⟨moduliSetup.1, generalSetup.1, ?_⟩
  rw [moduliSetup.1, generalSetup.1]
  decide

theorem general_compensator_construction_exposes_controlled_recovery
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction) :
    flow.matterDynamicsRecoveredBetween
        .compensatedMatterTheory .originalMatterFlow ∧
      flow.weaklyCoupled .dilatonSpectator .originalMatterFlow ∧
      flow.physicalCosmologicalConstant = 0 := by
  rcases construction with
    ⟨_origin, _replacement, _unitVEV, recovered,
      _anomalyAbsent, weak, _ultraviolet, _infrared, vacuumEnergy⟩
  exact ⟨recovered, weak, vacuumEnergy⟩

/--
The compensator construction and total anomaly matching reproduce the same
low-energy coefficient data as in the moduli-space route.
-/
def CompensatorAnomalyMatchingPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.GeneralCompensatorConstruction →
    flow.totalAnomalyMatched .eulerA →
      flow.DilatonLowEnergyData

def GeneralFlowConclusion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ATheoremConclusion ∧ flow.MonotoneAFunction

theorem general_unitary_rg_flow_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (totalMatching : flow.totalAnomalyMatched .eulerA)
    (matching : flow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation)
    (runningData : flow.DispersiveRunningFunctionData) :
    flow.GeneralFlowConclusion := by
  have lowEnergyData := matching construction totalMatching
  have lowEnergy :=
    flow.low_energy_theorem_from_anomaly_data lowEnergyData
  rcases flow.cross_section_data_from_unitarity_and_nontriviality
      unitary nontrivial unitarityPrinciple scatteringPrinciple with
    ⟨optical, crossSection⟩
  have sumRule :=
    flow.cross_section_sum_rule_from_contour_and_optical_theorem
      lowEnergy dispersiveAssumptions optical contour conversion
  constructor
  · exact flow.a_theorem_from_dilaton_dispersion
      lowEnergy dispersiveAssumptions positiveDecayConstant unitary
        nontrivial unitarityPrinciple scatteringPrinciple contour
          conversion integralPositivity
  · exact flow.monotone_interpolating_function_from_dispersion
      sumRule positiveDecayConstant runningData

/-- The free scalar flows from one massless UV scalar to the empty IR theory. -/
def FreeScalarEndpointAnomalies
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.origin = .freeMassiveScalar ∧
    flow.AUV = freeScalarEulerAnomaly ∧
    flow.AIR = 0

/--
The final Appendix B effective action is read as the normalized Euler-anomaly
difference of the matter flow.
-/
def FreeScalarAnomalyReadOff
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.fourDerivativeEffectiveCoefficient =
    2 * flow.AnomalyDifference

/--
Appendix B's explicit one-loop check. The loop integration is an imported
calculation, but its compensated coupling, source, coefficients, endpoint
anomalies, and pair threshold are all represented exactly.
-/
def FreeScalarCompensatedSetup
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.PositiveMass ∧
    flow.IsWeakSpectatorLimit ∧
    data.HasCompensatedMassCoupling ∧
    data.HasPaperFluctuationSource

def FreeScalarOneLoopCalculation
    (_flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.HasPaperOneLoopCoefficients

def FreeScalarDispersionThreshold
    (_flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.HasPairProductionThreshold

def FreeScalarAnomalyCheck
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  flow.FreeScalarEndpointAnomalies ∧
    flow.FreeScalarAnomalyReadOff data

def FreeMassiveScalarCalculation
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  flow.FreeScalarCompensatedSetup data ∧
    flow.FreeScalarOneLoopCalculation data ∧
    flow.FreeScalarDispersionThreshold data ∧
    flow.FreeScalarEndpointAnomalies

theorem free_scalar_endpoint_difference_is_paper_value
    (flow : RGFlowFramework Scale Mass)
    (endpoints : flow.FreeScalarEndpointAnomalies) :
    flow.AnomalyDifference = freeScalarEulerAnomaly := by
  rcases endpoints with ⟨_, ultraviolet, infrared⟩
  unfold AnomalyDifference
  rw [ultraviolet, infrared]
  ring

theorem free_scalar_loop_coefficient_matches_endpoint_anomaly_difference
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (coefficients : flow.FreeScalarOneLoopCalculation data)
    (endpoints : flow.FreeScalarEndpointAnomalies) :
    flow.FreeScalarAnomalyReadOff data := by
  unfold FreeScalarOneLoopCalculation at coefficients
  unfold FreeScalarAnomalyReadOff
  rw [coefficients.2.2,
    flow.free_scalar_endpoint_difference_is_paper_value endpoints]
  exact free_scalar_four_derivative_coefficient_matches_anomaly

theorem free_scalar_anomaly_check_from_one_loop
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (coefficients : flow.FreeScalarOneLoopCalculation data)
    (endpoints : flow.FreeScalarEndpointAnomalies) :
    flow.FreeScalarAnomalyCheck data :=
  ⟨endpoints,
    flow.free_scalar_loop_coefficient_matches_endpoint_anomaly_difference
      data coefficients endpoints⟩

theorem free_scalar_anomaly_check_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (coefficients : flow.FreeScalarOneLoopCalculation data)
    (anomalyCheck : flow.FreeScalarAnomalyCheck data) :
    flow.ATheoremConclusion := by
  have coefficientValue := coefficients.2.2
  have coefficientMatches := anomalyCheck.2
  have anomalyPositive := free_scalar_euler_anomaly_positive
  unfold FreeScalarAnomalyReadOff at coefficientMatches
  rw [coefficientValue,
    free_scalar_four_derivative_coefficient_matches_anomaly] at coefficientMatches
  unfold AnomalyDifference ATheoremConclusion AUV AIR at *
  linarith

theorem free_massive_scalar_check_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (calculation : flow.FreeMassiveScalarCalculation data) :
    flow.ATheoremConclusion := by
  rcases calculation with
    ⟨_, coefficients, _, endpoints⟩
  have anomalyCheck :=
    flow.free_scalar_anomaly_check_from_one_loop
      data coefficients endpoints
  exact flow.free_scalar_anomaly_check_obeys_a_theorem
    data coefficients anomalyCheck

def GradientFlowQuestionRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.gradientFlowQuestionOpenFor flow.origin

def CardyIntermediateScaleRelationRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.cardyIntermediateScaleQuestionOpenFor flow.origin

def CorrelatorOnlyProofRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.correlatorOnlyProofQuestionOpenFor flow.origin

def OddDimensionalAnalogueRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.oddDimensionalAnalogueQuestionOpenIn 3

end RGFlowFramework

end PhysicsLogic.Papers.KomargodskiSchwimmer2011
