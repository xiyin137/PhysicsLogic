import PhysicsLogic.Framework.MomentumResolvedVariationalBound
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formal Logic of Feynman and Cohen 1956

This module parses R. P. Feynman and M. Cohen, *Energy Spectrum of the
Excitations in Liquid Helium*, Physical Review 102 (1956), 1189-1204.

The formalization retains the paper's physical inference rather than only its
headline gap estimate. It distinguishes the inherited Landau spectrum, the
simple density-mode variational benchmark, the localized-current diagnosis,
the foreign-atom return-flow mechanism, the symmetrized and then linearized
many-body trial state, diffraction input, zero-temperature correlation
identities, the corrected Kirkwood approximation, separate norm and numerator
calculations, variational ordering, numerical optimization, momentum-regime
qualifications, the error budget, and the qualified vortex interpretation.

Calculation and assessment propositions occur only as theorem premises.
Established results contain the physical outputs, never implication-valued
proof contracts. The shared momentum-resolved variational component is used
only after the paper-local route has produced those outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FeynmanCohen1956

open PhysicsLogic.Framework

universe u

structure FeynmanCohenTypes where
  Description : Type u
  Liquid : Type u
  State : Type u
  Momentum : Type u
  Mode : Type u
  Spectrum : Type u
  StructureFactor : Type u
  CorrelationData : Type u
  NormWeight : Type u
  EnergyNumerator : Type u
  FlowPattern : Type u
  Parameter : Type u
  Energy : Type u
  Regime : Type u

inductive FeynmanCohenTheory where
  | correlatedReturnFlowTheory
deriving DecidableEq, Repr

inductive FeynmanCohenWorld where
  | liquidHeliumFour
deriving DecidableEq, Repr

/-!
The dependent paper-local refinement route. This token does not count as
independent evidence for extracting the shared variational framework.
-/
inductive FeynmanCohenMomentumResolvedVariationalDerivation where
  | symmetrizedLinearizedBackflowWithControlledCorrelationQuotient
deriving DecidableEq, Repr

/--
Paper-local value readout for the central scalar variational formulas in
Physical Review pp. 1190 and 1200. It retains equation (9)'s simple
density-mode energy, equation (61)'s improved backflow quotient after the
paper's stated omissions and approximations, and equation (63)'s optimized
roton momentum and gap. Correlation integrals and minimization remain
separate imported calculations.
-/
structure VariationalEnergyFormulaReadout (Momentum : Type u) where
  selectedMomentum : Momentum
  improvedRotonMomentum : Momentum
  reducedPlanckConstantValue : Real
  heliumAtomMassValue : Real
  momentumWavenumberValueAt : Momentum -> Real
  structureFactorValueAt : Momentum -> Real
  simpleTrialEnergyValueAt : Momentum -> Real
  lowestSectorEnergyValueAt : Momentum -> Real
  improvedTrialEnergyValueAt : Momentum -> Real
  improvedToSimpleRatioValueAt : Momentum -> Real
  returnFlowStrengthValueAt : Momentum -> Real
  iTwoAValueAt : Momentum -> Real
  iNineValueAt : Momentum -> Real
  simpleGapKelvinValue : Real
  thermodynamicGapKelvinValue : Real
  improvedGapKelvinValue : Real

namespace VariationalEnergyFormulaReadout

variable {Momentum : Type u}

noncomputable def equationSixtyOneNumeratorValueAt
    (readout : VariationalEnergyFormulaReadout Momentum)
    (momentum : Momentum) : Real :=
  let k := readout.momentumWavenumberValueAt momentum
  let strength := readout.returnFlowStrengthValueAt momentum
  let iTwoA := readout.iTwoAValueAt momentum
  1 +
    strength * ((186 : Real) / 1000 + (1117 : Real) / 1000 * iTwoA) +
      strength ^ 2 *
        ((246 : Real) / 10000 +
          (49 : Real) / 10000 * k ^ 2 +
            (108 : Real) / 1000 * iTwoA)

noncomputable def equationSixtyOneDenominatorValueAt
    (readout : VariationalEnergyFormulaReadout Momentum)
    (momentum : Momentum) : Real :=
  let k := readout.momentumWavenumberValueAt momentum
  let strength := readout.returnFlowStrengthValueAt momentum
  let structureFactor := readout.structureFactorValueAt momentum
  let iNine := readout.iNineValueAt momentum
  1 +
    strength * (k * iNine / structureFactor) +
      strength ^ 2 * ((49 : Real) / 10000 * k ^ 2 / structureFactor)

/--
The selected formulas use positive hbar, helium mass, wave numbers, and
structure factors. Equation (61)'s displayed quotient also needs its selected
denominator to be nonzero.
-/
def FormulaDomainAt
    (readout : VariationalEnergyFormulaReadout Momentum) : Prop :=
  0 < readout.reducedPlanckConstantValue /\
    0 < readout.heliumAtomMassValue /\
      0 < readout.momentumWavenumberValueAt readout.selectedMomentum /\
        0 <
          readout.momentumWavenumberValueAt readout.improvedRotonMomentum /\
          0 < readout.structureFactorValueAt readout.selectedMomentum /\
            0 <
              readout.structureFactorValueAt readout.improvedRotonMomentum /\
              readout.equationSixtyOneDenominatorValueAt
                readout.selectedMomentum ≠ 0

/--
Physical Review p. 1190, equation (9): the simple density-mode trial gives
`E_1(k) = hbar^2 k^2 / (2 m S(k))` at positive wave number and
positive structure factor.
-/
def EquationNineSimpleTrialEnergyAt
    (readout : VariationalEnergyFormulaReadout Momentum) : Prop :=
  forall momentum,
    0 < readout.momentumWavenumberValueAt momentum ->
      0 < readout.structureFactorValueAt momentum ->
        readout.simpleTrialEnergyValueAt momentum =
          readout.reducedPlanckConstantValue ^ 2 *
              readout.momentumWavenumberValueAt momentum ^ 2 /
            (2 * readout.heliumAtomMassValue *
              readout.structureFactorValueAt momentum)

/--
The headline comparison retained near equations (3), (4), and (9): the simple
trial gives 19.1 K while thermodynamic input requires 9.6 K.
-/
def ReportedSimpleAndThermodynamicGapValuesAt
    (readout : VariationalEnergyFormulaReadout Momentum) : Prop :=
  readout.simpleGapKelvinValue = (191 : Real) / 10 /\
    readout.thermodynamicGapKelvinValue = (96 : Real) / 10

/--
Physical Review p. 1200, equation (61): after the explicitly stated omitted
terms and approximations, the true lowest energy lies below the printed
backflow quotient, and the quotient equals `E_2(k)/E_1(k)`.
-/
def EquationSixtyOneImprovedQuotientAt
    (readout : VariationalEnergyFormulaReadout Momentum) : Prop :=
  readout.lowestSectorEnergyValueAt readout.selectedMomentum /
      readout.simpleTrialEnergyValueAt readout.selectedMomentum <
    readout.improvedToSimpleRatioValueAt readout.selectedMomentum /\
    readout.improvedToSimpleRatioValueAt readout.selectedMomentum =
      readout.equationSixtyOneNumeratorValueAt readout.selectedMomentum /
        readout.equationSixtyOneDenominatorValueAt
          readout.selectedMomentum /\
      readout.improvedTrialEnergyValueAt readout.selectedMomentum /
          readout.simpleTrialEnergyValueAt readout.selectedMomentum =
        readout.improvedToSimpleRatioValueAt readout.selectedMomentum

/--
Physical Review p. 1200, equation (63): after reinstating the small omitted
terms at the located minimum, the selected roton momentum is 1.85 inverse
Angstrom and the reported gap is 11.5 K.
-/
def EquationSixtyThreeOptimizedGapAt
    (readout : VariationalEnergyFormulaReadout Momentum) : Prop :=
  readout.momentumWavenumberValueAt readout.improvedRotonMomentum =
      (185 : Real) / 100 /\
    readout.improvedGapKelvinValue = (115 : Real) / 10

def SourceFormulaAt
    (readout : VariationalEnergyFormulaReadout Momentum) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationNineSimpleTrialEnergyAt /\
      readout.ReportedSimpleAndThermodynamicGapValuesAt /\
        readout.EquationSixtyOneImprovedQuotientAt /\
          readout.EquationSixtyThreeOptimizedGapAt

theorem equation_nine_makes_selected_simple_energy_positive
    (readout : VariationalEnergyFormulaReadout Momentum)
    (domain : readout.FormulaDomainAt)
    (equationNine : readout.EquationNineSimpleTrialEnergyAt) :
    0 < readout.simpleTrialEnergyValueAt readout.selectedMomentum := by
  rcases domain with
    ⟨hbarPositive, massPositive, selectedMomentumPositive,
      _improvedMomentumPositive, selectedStructurePositive,
      _improvedStructurePositive, _denominatorNonzero⟩
  rw [equationNine readout.selectedMomentum selectedMomentumPositive
    selectedStructurePositive]
  positivity

namespace Countermodels

def wrongNamedVariationalEnergyReadout :
    VariationalEnergyFormulaReadout Unit where
  selectedMomentum := ()
  improvedRotonMomentum := ()
  reducedPlanckConstantValue := 1
  heliumAtomMassValue := 1
  momentumWavenumberValueAt := fun _ => 1
  structureFactorValueAt := fun _ => 1
  simpleTrialEnergyValueAt := fun _ => 0
  lowestSectorEnergyValueAt := fun _ => 0
  improvedTrialEnergyValueAt := fun _ => 0
  improvedToSimpleRatioValueAt := fun _ => 0
  returnFlowStrengthValueAt := fun _ => 0
  iTwoAValueAt := fun _ => 0
  iNineValueAt := fun _ => 0
  simpleGapKelvinValue := 0
  thermodynamicGapKelvinValue := 0
  improvedGapKelvinValue := 0

def NamedVariationalEnergyOutputsAt
    (readout : VariationalEnergyFormulaReadout Unit) : Prop :=
  readout.FormulaDomainAt

/--
A named simple/improved variational output does not provide equations (9),
(61), and (63) or the printed reported gap values.
-/
theorem named_variational_outputs_do_not_supply_printed_energy_formulas :
    NamedVariationalEnergyOutputsAt wrongNamedVariationalEnergyReadout /\
      Not wrongNamedVariationalEnergyReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedVariationalEnergyOutputsAt, FormulaDomainAt,
      equationSixtyOneDenominatorValueAt,
      wrongNamedVariationalEnergyReadout]
  · intro formulas
    have equationNine := formulas.2.1
    have selected :=
      equationNine () (by norm_num [wrongNamedVariationalEnergyReadout])
        (by norm_num [wrongNamedVariationalEnergyReadout])
    norm_num [wrongNamedVariationalEnergyReadout] at selected

end Countermodels

end VariationalEnergyFormulaReadout

structure CorrelatedExcitationFramework (T : FeynmanCohenTypes) where
  description : T.Description
  helium : T.Liquid
  groundState : T.State
  simpleTrial : T.State
  localizedPacket : T.State
  foreignAtomTrial : T.State
  exactReturnFlowTrial : T.State
  improvedTrial : T.State
  twoExcitationState : T.State
  selectedMomentum : T.Momentum
  improvedRotonMomentum : T.Momentum
  densityMode : T.Mode
  landauSpectrum : T.Spectrum
  simpleTrialSpectrum : T.Spectrum
  improvedTrialSpectrum : T.Spectrum
  structureFactor : T.StructureFactor
  twoBodyData : T.CorrelationData
  threeBodyApproximation : T.CorrelationData
  correctedThreeBodyData : T.CorrelationData
  higherCorrelationEstimate : T.CorrelationData
  directedCurrent : T.FlowPattern
  returnFlow : T.FlowPattern
  returnFlowStrength : T.Parameter
  improvedNormWeight : T.NormWeight
  improvedEnergyNumerator : T.EnergyNumerator
  simpleTrialEnergy : T.Energy
  trialEnergy : T.Energy
  lowestSectorEnergy : T.Energy
  simpleRotonGap : T.Energy
  thermodynamicRotonGap : T.Energy
  improvedRotonGap : T.Energy
  threeBodyGapError : T.Energy
  fourBodyGapError : T.Energy
  largeMomentumDataGapError : T.Energy
  combinedGapError : T.Energy
  selectedMomentumRegime : T.Regime
  phononRegime : T.Regime
  rotonRegime : T.Regime
  highMomentumRegime : T.Regime
  variationalEnergyFormulaReadout :
    VariationalEnergyFormulaReadout T.Momentum

  reducedPlanckConstantValueRepresentsAt : Real -> Prop
  heliumAtomMassValueRepresentsAt : Real -> T.Liquid -> Prop
  momentumWavenumberValueRepresentsAt : Real -> T.Momentum -> Prop
  structureFactorValueRepresentsAt :
    Real -> T.StructureFactor -> T.Momentum -> Prop
  simpleTrialEnergyValueRepresentsAt :
    Real -> T.Energy -> T.Momentum -> Prop
  lowestSectorEnergyValueRepresentsAt :
    Real -> T.Energy -> T.Momentum -> Prop
  improvedTrialEnergyValueRepresentsAt :
    Real -> T.Energy -> T.Momentum -> Prop
  returnFlowStrengthValueRepresentsAt :
    Real -> T.Parameter -> T.Momentum -> Prop
  iTwoAValueRepresentsAt :
    Real -> T.CorrelationData -> T.Momentum -> Prop
  iNineValueRepresentsAt :
    Real -> T.CorrelationData -> T.Momentum -> Prop
  reportedEnergyKelvinValueRepresentsAt : Real -> T.Energy -> Prop

  descriptionValidAt : T.Description → T.Regime → Prop
  descriptionModelsLiquidAt :
    T.Description → T.Liquid → T.Regime → Prop
  groundStateSelectedAt :
    T.State → T.Liquid → T.Regime → Prop
  nonzeroMomentumSelectedAt :
    T.Momentum → T.Liquid → T.Regime → Prop
  densityModeSelectedAt :
    T.Mode → T.Momentum → T.Liquid → T.Regime → Prop

  landauSpectrumSelectedAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  landauSpectrumHasPhononMaximumRotonRiseAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  landauPhononBranchLinearAtSmallMomentumAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  landauRotonInterpretedAsFluidRotationAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  thermodynamicGapApproximatelyNinePointSixKelvinAt :
    T.Energy → T.Liquid → T.Regime → Prop

  periodicBoundaryConditionUsedAt :
    T.Liquid → T.Regime → Prop
  simpleTrialConstructedAt :
    T.State → T.Mode → T.State → T.Momentum →
      T.Liquid → T.Regime → Prop
  distinctMomentumTrialStatesOrthogonalAt :
    T.State → T.Liquid → T.Regime → Prop
  centerOfMassTranslationExcludedByMomentumScaleAt :
    T.State → T.Momentum → T.Liquid → T.Regime → Prop
  simpleTrialEnergyCalculatedAt :
    T.Energy → T.StructureFactor → T.Momentum →
      T.State → T.Liquid → T.Regime → Prop
  simpleTrialSpectrumUpperBoundsTrueSpectrumAt :
    T.Spectrum → T.Spectrum → T.Liquid → T.Regime → Prop
  simpleTrialUpperBoundsSectorMinimumAt :
    T.Energy → T.Energy → T.Momentum →
      T.Liquid → T.Regime → Prop
  simpleTrialExactForPhononLimitAt :
    T.State → T.Liquid → T.Regime → Prop
  simpleGapApproximatelyNineteenPointOneKelvinAt :
    T.Energy → T.Liquid → T.Regime → Prop
  simpleGapDisagreesWithThermodynamicsAt :
    T.Energy → T.Energy → T.Liquid → T.Regime → Prop

  localizedPacketConstructedFromSimpleTrialAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  localizedPacketScaleBetweenWavelengthAndBoxAt :
    T.State → T.Liquid → T.Regime → Prop
  localizedPacketMovesAtGroupVelocityAt :
    T.State → T.Spectrum → T.Liquid → T.Regime → Prop
  localizedPacketDensityApproximatelyUniformAt :
    T.State → T.Liquid → T.Regime → Prop
  localizedPacketCarriesDirectedCurrentAt :
    T.State → T.FlowPattern → T.Liquid → T.Regime → Prop
  localizedPacketCurrentConcentratedWithoutDensityChangeAt :
    T.State → T.FlowPattern → T.Liquid → T.Regime → Prop
  stationaryPacketRequiresDivergenceFreeCurrentAt :
    T.State → T.Liquid → T.Regime → Prop
  simplePacketViolatesCurrentConservationAt :
    T.State → T.FlowPattern → T.Liquid → T.Regime → Prop

  returnFlowPatternConstructedAt :
    T.FlowPattern → T.State → T.Liquid → T.Regime → Prop
  returnFlowBoundaryConditionVanishesAtInfinityAt :
    T.FlowPattern → T.Liquid → T.Regime → Prop
  variationSelectsCurrentConservingReturnFlowAt :
    T.FlowPattern → T.State → T.Liquid → T.Regime → Prop
  returnFlowLowersLocalizedEnergyAt :
    T.FlowPattern → T.State → T.Liquid → T.Regime → Prop
  foreignAtomTrialConstructedAt :
    T.State → T.FlowPattern → T.Liquid → T.Regime → Prop
  foreignAtomBackflowCalculationSupportsMechanismAt :
    T.FlowPattern → T.Liquid → T.Regime → Prop
  foreignAtomBackflowMatchesClassicalStrengthAt :
    T.Parameter → T.Liquid → T.Regime → Prop

  exactReturnFlowTrialConstructedAt :
    T.State → T.State → T.FlowPattern → T.Liquid → T.Regime → Prop
  identicalParticleReturnFlowSymmetrizedAt :
    T.State → T.Liquid → T.Regime → Prop
  linearizedReturnFlowTrialUsedAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  linearizationEnergyEffectEstimatedNearSixPercentAt :
    T.State → T.Liquid → T.Regime → Prop
  improvedTrialConstructedAt :
    T.State → T.State → T.FlowPattern → T.Parameter →
      T.Liquid → T.Regime → Prop
  improvedTrialNonzeroAt :
    T.State → T.Liquid → T.Regime → Prop
  improvedTrialNormalizedAt :
    T.State → T.Liquid → T.Regime → Prop
  improvedTrialOrthogonalToGroundStateAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  improvedTrialCarriesSelectedMomentumAt :
    T.State → T.Momentum → T.Liquid → T.Regime → Prop
  improvedTrialAdmissibleAtSelectedMomentumAt :
    T.State → T.Momentum → T.Liquid → T.Regime → Prop

  improvedTrialInterpretedAsMicroscopicVortexRingAt :
    T.State → T.FlowPattern → T.Liquid → T.Regime → Prop
  vortexRingRadiusNearAtomicSpacingAt :
    T.State → T.Liquid → T.Regime → Prop
  vortexForwardPassageHasDistributedReturnFlowAt :
    T.State → T.FlowPattern → T.Liquid → T.Regime → Prop
  vortexRingHasNoMacroscopicForwardDriftAt :
    T.State → T.Liquid → T.Regime → Prop
  vortexRingLocationQuantumDelocalizedAt :
    T.State → T.Liquid → T.Regime → Prop
  vortexEffectiveInertiaExceedsSingleAtomAt :
    T.State → T.Liquid → T.Regime → Prop
  vortexRingInterpretationEstablishedAsExactOntologyAt :
    T.State → T.Liquid → T.Regime → Prop

  twoBodyCorrelationTakenFromDiffractionAt :
    T.CorrelationData → T.StructureFactor →
      T.Liquid → T.Regime → Prop
  structureFactorNormalizationAdjustedAt :
    T.StructureFactor → T.Liquid → T.Regime → Prop
  lowMomentumStructureFactorExtrapolatedToZeroTemperatureAt :
    T.StructureFactor → T.Liquid → T.Regime → Prop
  largeMomentumStructureFactorUncertainAt :
    T.StructureFactor → T.Liquid → T.Regime → Prop
  integralsDesignedInsensitiveToLargeMomentumDataAt :
    T.StructureFactor → T.Liquid → T.Regime → Prop
  exactThreeBodyCorrelationUnavailableAt :
    T.Liquid → T.Regime → Prop

  zeroTemperaturePairCountingIdentityDerivedAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop
  zeroTemperatureThreeBodyIdentityUsedAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop
  rigorousProofOfThreeBodyIdentityAvailableAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop
  threeBodyIdentityHasCorrectShortAndLongDistanceLimitsAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop

  kirkwoodThreeBodyApproximationUsedAt :
    T.CorrelationData → T.CorrelationData →
      T.Liquid → T.Regime → Prop
  exactKirkwoodErrorExpressionDerivedAt :
    T.CorrelationData → T.CorrelationData →
      T.Liquid → T.Regime → Prop
  kirkwoodErrorCorrectionEstimatedAt :
    T.CorrelationData → T.CorrelationData →
      T.Liquid → T.Regime → Prop
  residualThreeBodyUncertaintyNegligibleForGapAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop
  lowOrderIntegralMethodsComparedAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop
  higherCorrelationTermsEstimatedOrOmittedAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop
  numericalIntegralsEvaluatedAt :
    T.CorrelationData → T.CorrelationData → T.CorrelationData →
      T.Liquid → T.Regime → Prop
  integralApproximationUncertaintyRetainedAt :
    T.CorrelationData → T.Liquid → T.Regime → Prop

  improvedTrialNormWeightCalculatedAt :
    T.NormWeight → T.State → T.State → T.CorrelationData →
      T.Liquid → T.Regime → Prop
  improvedTrialNormWeightNonzeroAt :
    T.NormWeight → T.State → T.Liquid → T.Regime → Prop
  improvedEnergyNumeratorCalculatedAt :
    T.EnergyNumerator → T.State → T.State → T.CorrelationData →
      T.Liquid → T.Regime → Prop
  improvedTrialEnergyExpectationIsNumeratorOverNormAt :
    T.Energy → T.EnergyNumerator → T.NormWeight →
      T.State → T.State → T.CorrelationData →
      T.Liquid → T.Regime → Prop
  lowestExcitationEnergySelectedAt :
    T.Energy → T.Momentum → T.Liquid → T.Regime → Prop
  improvedTrialEnergyUpperBoundsLowestExcitationAt :
    T.Energy → T.Energy → T.Momentum →
      T.Liquid → T.Regime → Prop
  improvedTrialEnergyEqualsExactSectorMinimumAt :
    T.Energy → T.Energy → T.Momentum →
      T.Liquid → T.Regime → Prop
  improvedSingleModeSaturatesDensityResponseAt :
    T.Mode → T.Momentum → T.Liquid → T.Regime → Prop

  returnFlowStrengthOptimizedAt :
    T.Parameter → T.Energy → T.Liquid → T.Regime → Prop
  optimizedStrengthNearClassicalCurrentValueAt :
    T.Parameter → T.Liquid → T.Regime → Prop
  improvedRotonMomentumCalculatedAt :
    T.Momentum → T.Spectrum → T.Liquid → T.Regime → Prop
  improvedGapCalculatedAsElevenPointFiveKelvinAt :
    T.Energy → T.Liquid → T.Regime → Prop

  improvedSpectrumNumericallyEvaluatedOnlyAboveMinimumMomentumAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  improvedTrialReducesToExactPhononAtSmallMomentumAt :
    T.State → T.Liquid → T.Regime → Prop
  highMomentumSingleModeAboveTwoExcitationStateAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  highMomentumComputedBranchAcceptedAsLowestSpectrumAt :
    T.Energy → T.Liquid → T.Regime → Prop
  linearizedBackflowReturnsTowardSimpleSpectrumAtHighMomentumAt :
    T.Spectrum → T.Spectrum → T.Liquid → T.Regime → Prop
  nonlinearBackflowHighMomentumReductionConjecturedAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  nonlinearHighMomentumSpectrumCalculatedAt :
    T.Spectrum → T.Liquid → T.Regime → Prop

  threeBodyGapErrorEstimatedAt :
    T.Energy → T.Liquid → T.Regime → Prop
  fourBodyGapErrorEstimatedAt :
    T.Energy → T.Liquid → T.Regime → Prop
  largeMomentumDataGapErrorEstimatedAt :
    T.Energy → T.Liquid → T.Regime → Prop
  combinedGapUncertaintyEstimatedAt :
    T.Energy → T.Liquid → T.Regime → Prop
  improvedGapEstimatedBetweenTenPointNineAndTwelvePointOneAt :
    T.Energy → T.Liquid → T.Regime → Prop
  goodVariationalEnergyGuaranteesAllObservablesAccurateAt :
    T.State → T.Liquid → T.Regime → Prop
  improvedWaveFunctionJudgedReasonablePhysicalDescriptionAt :
    T.State → T.Liquid → T.Regime → Prop

  improvedSpectrumRotonCurvatureTooSmallAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  phononRotonHumpLowerThanNaiveLandauAt :
    T.Spectrum → T.Spectrum → T.Liquid → T.Regime → Prop
  independentExcitationGasBreaksAtHighPopulationAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  spectrumCorrectionsExpectedToImproveThermodynamicsAt :
    T.Spectrum → T.Liquid → T.Regime → Prop

  theoryUsesSharedVariationalModelAt :
    FeynmanCohenTheory →
      MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.NormWeight
          T.EnergyNumerator T.Energy T.Regime → Prop
  sharedVariationalModelRepresentsWorldAt :
    MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.NormWeight
          T.EnergyNumerator T.Energy T.Regime →
      FeynmanCohenWorld → Prop
  theoryAcceptsSharedClaimAt :
    FeynmanCohenTheory →
      MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.NormWeight
          T.EnergyNumerator T.Energy T.Regime →
      MomentumResolvedVariationalClaim → Prop
  worldRealizesSharedClaimAt :
    FeynmanCohenWorld →
      MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.NormWeight
          T.EnergyNumerator T.Energy T.Regime →
      MomentumResolvedVariationalClaim → Prop

namespace CorrelatedExcitationFramework

variable {T : FeynmanCohenTypes}

/--
The scalar readout must be owned by the same selected momenta, structure
factor, energies, return-flow strength, corrected-correlation data, and
reported gap energies used by the paper-local routes.
-/
def VariationalEnergyFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : CorrelatedExcitationFramework T) : Prop :=
  let readout := framework.variationalEnergyFormulaReadout
  readout.selectedMomentum = framework.selectedMomentum /\
    readout.improvedRotonMomentum = framework.improvedRotonMomentum /\
      framework.reducedPlanckConstantValueRepresentsAt
          readout.reducedPlanckConstantValue /\
        framework.heliumAtomMassValueRepresentsAt
            readout.heliumAtomMassValue framework.helium /\
          framework.momentumWavenumberValueRepresentsAt
              (readout.momentumWavenumberValueAt readout.selectedMomentum)
              framework.selectedMomentum /\
            framework.momentumWavenumberValueRepresentsAt
                (readout.momentumWavenumberValueAt
                  readout.improvedRotonMomentum)
                framework.improvedRotonMomentum /\
              framework.structureFactorValueRepresentsAt
                  (readout.structureFactorValueAt readout.selectedMomentum)
                  framework.structureFactor framework.selectedMomentum /\
                framework.structureFactorValueRepresentsAt
                    (readout.structureFactorValueAt
                      readout.improvedRotonMomentum)
                    framework.structureFactor framework.improvedRotonMomentum /\
                  framework.simpleTrialEnergyValueRepresentsAt
                      (readout.simpleTrialEnergyValueAt
                        readout.selectedMomentum)
                      framework.simpleTrialEnergy framework.selectedMomentum /\
                    framework.lowestSectorEnergyValueRepresentsAt
                        (readout.lowestSectorEnergyValueAt
                          readout.selectedMomentum)
                        framework.lowestSectorEnergy framework.selectedMomentum /\
                      framework.improvedTrialEnergyValueRepresentsAt
                          (readout.improvedTrialEnergyValueAt
                            readout.selectedMomentum)
                          framework.trialEnergy framework.selectedMomentum /\
                        framework.returnFlowStrengthValueRepresentsAt
                            (readout.returnFlowStrengthValueAt
                              readout.selectedMomentum)
                            framework.returnFlowStrength framework.selectedMomentum /\
                          framework.iTwoAValueRepresentsAt
                              (readout.iTwoAValueAt readout.selectedMomentum)
                              framework.correctedThreeBodyData
                              framework.selectedMomentum /\
                            framework.iNineValueRepresentsAt
                                (readout.iNineValueAt
                                  readout.selectedMomentum)
                                framework.correctedThreeBodyData
                                framework.selectedMomentum /\
                              framework.reportedEnergyKelvinValueRepresentsAt
                                  readout.simpleGapKelvinValue
                                  framework.simpleRotonGap /\
                                framework.reportedEnergyKelvinValueRepresentsAt
                                    readout.thermodynamicGapKelvinValue
                                    framework.thermodynamicRotonGap /\
                                  framework.reportedEnergyKelvinValueRepresentsAt
                                      readout.improvedGapKelvinValue
                                      framework.improvedRotonGap

def EquationNineFormulaPackageAt
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.VariationalEnergyFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.variationalEnergyFormulaReadout.FormulaDomainAt /\
      framework.variationalEnergyFormulaReadout.EquationNineSimpleTrialEnergyAt /\
        VariationalEnergyFormulaReadout.ReportedSimpleAndThermodynamicGapValuesAt
          framework.variationalEnergyFormulaReadout

def EquationSixtyOneFormulaPackageAt
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.VariationalEnergyFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.variationalEnergyFormulaReadout.FormulaDomainAt /\
      VariationalEnergyFormulaReadout.EquationSixtyOneImprovedQuotientAt
        framework.variationalEnergyFormulaReadout

def EquationSixtyThreeFormulaPackageAt
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.VariationalEnergyFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.variationalEnergyFormulaReadout.FormulaDomainAt /\
      VariationalEnergyFormulaReadout.EquationSixtyThreeOptimizedGapAt
        framework.variationalEnergyFormulaReadout

theorem equation_nine_package_exposes_positive_selected_simple_energy
    (framework : CorrelatedExcitationFramework T)
    (package : framework.EquationNineFormulaPackageAt) :
    0 <
      framework.variationalEnergyFormulaReadout.simpleTrialEnergyValueAt
        framework.variationalEnergyFormulaReadout.selectedMomentum :=
  VariationalEnergyFormulaReadout.equation_nine_makes_selected_simple_energy_positive
    framework.variationalEnergyFormulaReadout package.2.1 package.2.2.1

/-! ## Spectrum inherited by the paper and the simple variational benchmark -/

def LandauSpectrumBenchmark
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.descriptionValidAt framework.description framework.rotonRegime ∧
    framework.descriptionModelsLiquidAt
        framework.description framework.helium framework.rotonRegime ∧
      framework.landauSpectrumSelectedAt
          framework.landauSpectrum framework.helium framework.rotonRegime ∧
        framework.landauSpectrumHasPhononMaximumRotonRiseAt
            framework.landauSpectrum framework.helium framework.rotonRegime ∧
          framework.landauPhononBranchLinearAtSmallMomentumAt
              framework.landauSpectrum framework.helium framework.phononRegime ∧
            framework.landauRotonInterpretedAsFluidRotationAt
                framework.landauSpectrum framework.helium framework.rotonRegime ∧
              framework.thermodynamicGapApproximatelyNinePointSixKelvinAt
                framework.thermodynamicRotonGap framework.helium
                  framework.rotonRegime

def SimpleTrialSetup
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.groundStateSelectedAt
      framework.groundState framework.helium framework.rotonRegime ∧
    framework.nonzeroMomentumSelectedAt
        framework.selectedMomentum framework.helium framework.rotonRegime ∧
      framework.densityModeSelectedAt
          framework.densityMode framework.selectedMomentum
            framework.helium framework.rotonRegime ∧
        framework.periodicBoundaryConditionUsedAt
          framework.helium framework.rotonRegime

def VariationalGroundStateMomentumSetup
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.descriptionValidAt framework.description framework.rotonRegime ∧
    framework.descriptionModelsLiquidAt
        framework.description framework.helium framework.rotonRegime ∧
      framework.groundStateSelectedAt
          framework.groundState framework.helium framework.rotonRegime ∧
        framework.nonzeroMomentumSelectedAt
            framework.selectedMomentum framework.helium
              framework.rotonRegime ∧
          framework.densityModeSelectedAt
            framework.densityMode framework.selectedMomentum
              framework.helium framework.rotonRegime

def SimpleTrialOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.simpleTrialConstructedAt
      framework.simpleTrial framework.densityMode framework.groundState
        framework.selectedMomentum framework.helium framework.rotonRegime ∧
    framework.distinctMomentumTrialStatesOrthogonalAt
        framework.simpleTrial framework.helium framework.rotonRegime ∧
      framework.centerOfMassTranslationExcludedByMomentumScaleAt
          framework.simpleTrial framework.selectedMomentum
            framework.helium framework.rotonRegime ∧
        framework.simpleTrialEnergyCalculatedAt
            framework.simpleTrialEnergy framework.structureFactor
              framework.selectedMomentum framework.simpleTrial
                framework.helium framework.rotonRegime ∧
          framework.simpleTrialSpectrumUpperBoundsTrueSpectrumAt
              framework.simpleTrialSpectrum framework.landauSpectrum
                framework.helium framework.rotonRegime ∧
            framework.simpleTrialUpperBoundsSectorMinimumAt
                framework.simpleTrialEnergy framework.lowestSectorEnergy
                  framework.selectedMomentum framework.helium
                    framework.rotonRegime ∧
              framework.simpleTrialExactForPhononLimitAt
                  framework.simpleTrial framework.helium framework.phononRegime ∧
                framework.simpleGapApproximatelyNineteenPointOneKelvinAt
                    framework.simpleRotonGap framework.helium
                      framework.rotonRegime ∧
                  framework.simpleGapDisagreesWithThermodynamicsAt
                    framework.simpleRotonGap framework.thermodynamicRotonGap
                      framework.helium framework.rotonRegime ∧
                    framework.EquationNineFormulaPackageAt

def SimpleTrialCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.SimpleTrialSetup → framework.SimpleTrialOutput

def EstablishedSimpleTrialBenchmark
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.LandauSpectrumBenchmark ∧
    framework.SimpleTrialSetup ∧ framework.SimpleTrialOutput

theorem landau_input_and_density_mode_calculation_establish_simple_benchmark
    (framework : CorrelatedExcitationFramework T)
    (landau : framework.LandauSpectrumBenchmark)
    (setup : framework.SimpleTrialSetup)
    (calculation : framework.SimpleTrialCalculation) :
    framework.EstablishedSimpleTrialBenchmark :=
  ⟨landau, setup, calculation setup⟩

theorem established_simple_benchmark_retains_equation_nine_formula_package
    (framework : CorrelatedExcitationFramework T)
    (benchmark : framework.EstablishedSimpleTrialBenchmark) :
    framework.EquationNineFormulaPackageAt := by
  rcases benchmark with ⟨_landau, _setup, output⟩
  rcases output with
    ⟨_constructed, _orthogonal, _centerOfMass, _energy, _spectrum,
      _sector, _phonon, _simpleGap, _disagreement, formula⟩
  exact formula

/-! ## Localized-current diagnosis and return flow -/

def LocalizedPacketDiagnosisOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.localizedPacketConstructedFromSimpleTrialAt
      framework.localizedPacket framework.simpleTrial
        framework.helium framework.rotonRegime ∧
    framework.localizedPacketScaleBetweenWavelengthAndBoxAt
        framework.localizedPacket framework.helium framework.rotonRegime ∧
      framework.localizedPacketMovesAtGroupVelocityAt
          framework.localizedPacket framework.simpleTrialSpectrum
            framework.helium framework.rotonRegime ∧
        framework.localizedPacketDensityApproximatelyUniformAt
            framework.localizedPacket framework.helium framework.rotonRegime ∧
          framework.localizedPacketCarriesDirectedCurrentAt
              framework.localizedPacket framework.directedCurrent
                framework.helium framework.rotonRegime ∧
            framework.localizedPacketCurrentConcentratedWithoutDensityChangeAt
                framework.localizedPacket framework.directedCurrent
                  framework.helium framework.rotonRegime ∧
              framework.stationaryPacketRequiresDivergenceFreeCurrentAt
                  framework.localizedPacket framework.helium
                    framework.rotonRegime ∧
                framework.simplePacketViolatesCurrentConservationAt
                  framework.localizedPacket framework.directedCurrent
                    framework.helium framework.rotonRegime

def LocalizedPacketDiagnosisCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedSimpleTrialBenchmark →
    framework.LocalizedPacketDiagnosisOutput

def EstablishedLocalizedPacketDiagnosis
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedSimpleTrialBenchmark ∧
    framework.LocalizedPacketDiagnosisOutput

theorem simple_trial_packet_calculation_establishes_continuity_failure
    (framework : CorrelatedExcitationFramework T)
    (simple : framework.EstablishedSimpleTrialBenchmark)
    (calculation : framework.LocalizedPacketDiagnosisCalculation) :
    framework.EstablishedLocalizedPacketDiagnosis :=
  ⟨simple, calculation simple⟩

def ReturnFlowMechanismOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.returnFlowPatternConstructedAt
      framework.returnFlow framework.localizedPacket
        framework.helium framework.rotonRegime ∧
    framework.returnFlowBoundaryConditionVanishesAtInfinityAt
        framework.returnFlow framework.helium framework.rotonRegime ∧
      framework.variationSelectsCurrentConservingReturnFlowAt
          framework.returnFlow framework.localizedPacket
            framework.helium framework.rotonRegime ∧
        framework.returnFlowLowersLocalizedEnergyAt
            framework.returnFlow framework.localizedPacket
              framework.helium framework.rotonRegime ∧
          framework.foreignAtomTrialConstructedAt
              framework.foreignAtomTrial framework.returnFlow
                framework.helium framework.rotonRegime ∧
            framework.foreignAtomBackflowCalculationSupportsMechanismAt
                framework.returnFlow framework.helium framework.rotonRegime ∧
              framework.foreignAtomBackflowMatchesClassicalStrengthAt
                framework.returnFlowStrength framework.helium
                  framework.rotonRegime

def ReturnFlowMechanismCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedLocalizedPacketDiagnosis →
    framework.ReturnFlowMechanismOutput

def EstablishedReturnFlowMechanism
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedLocalizedPacketDiagnosis ∧
    framework.ReturnFlowMechanismOutput

theorem continuity_failure_and_variation_establish_return_flow_mechanism
    (framework : CorrelatedExcitationFramework T)
    (diagnosis : framework.EstablishedLocalizedPacketDiagnosis)
    (calculation : framework.ReturnFlowMechanismCalculation) :
    framework.EstablishedReturnFlowMechanism :=
  ⟨diagnosis, calculation diagnosis⟩

def BackflowTrialOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.exactReturnFlowTrialConstructedAt
      framework.exactReturnFlowTrial framework.groundState
        framework.returnFlow framework.helium framework.rotonRegime ∧
    framework.identicalParticleReturnFlowSymmetrizedAt
        framework.exactReturnFlowTrial framework.helium
          framework.rotonRegime ∧
      framework.linearizedReturnFlowTrialUsedAt
          framework.improvedTrial framework.exactReturnFlowTrial
            framework.helium framework.rotonRegime ∧
        framework.linearizationEnergyEffectEstimatedNearSixPercentAt
            framework.improvedTrial framework.helium framework.rotonRegime ∧
          framework.improvedTrialConstructedAt
              framework.improvedTrial framework.groundState
                framework.returnFlow framework.returnFlowStrength
                  framework.helium framework.rotonRegime ∧
            framework.improvedTrialNonzeroAt
                framework.improvedTrial framework.helium
                  framework.rotonRegime ∧
              framework.improvedTrialNormalizedAt
                  framework.improvedTrial framework.helium
                    framework.rotonRegime ∧
                framework.improvedTrialOrthogonalToGroundStateAt
                    framework.improvedTrial framework.groundState
                      framework.helium framework.rotonRegime ∧
                  framework.improvedTrialCarriesSelectedMomentumAt
                      framework.improvedTrial framework.selectedMomentum
                        framework.helium framework.rotonRegime ∧
                    framework.improvedTrialAdmissibleAtSelectedMomentumAt
                      framework.improvedTrial framework.selectedMomentum
                        framework.helium framework.rotonRegime

def BackflowTrialCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedReturnFlowMechanism → framework.BackflowTrialOutput

def EstablishedBackflowTrial
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedReturnFlowMechanism ∧ framework.BackflowTrialOutput

theorem return_flow_mechanism_establishes_symmetrized_linearized_trial
    (framework : CorrelatedExcitationFramework T)
    (mechanism : framework.EstablishedReturnFlowMechanism)
    (calculation : framework.BackflowTrialCalculation) :
    framework.EstablishedBackflowTrial :=
  ⟨mechanism, calculation mechanism⟩

def VortexInterpretationOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.improvedTrialInterpretedAsMicroscopicVortexRingAt
      framework.improvedTrial framework.returnFlow
        framework.helium framework.rotonRegime ∧
    framework.vortexRingRadiusNearAtomicSpacingAt
        framework.improvedTrial framework.helium framework.rotonRegime ∧
      framework.vortexForwardPassageHasDistributedReturnFlowAt
          framework.improvedTrial framework.returnFlow
            framework.helium framework.rotonRegime ∧
        framework.vortexRingHasNoMacroscopicForwardDriftAt
            framework.improvedTrial framework.helium framework.rotonRegime ∧
          framework.vortexRingLocationQuantumDelocalizedAt
              framework.improvedTrial framework.helium framework.rotonRegime ∧
            framework.vortexEffectiveInertiaExceedsSingleAtomAt
                framework.improvedTrial framework.helium framework.rotonRegime ∧
              ¬framework.vortexRingInterpretationEstablishedAsExactOntologyAt
                framework.improvedTrial framework.helium framework.rotonRegime

def VortexInterpretationAssessment
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedBackflowTrial → framework.VortexInterpretationOutput

def EstablishedQualifiedVortexInterpretation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedBackflowTrial ∧ framework.VortexInterpretationOutput

theorem backflow_trial_and_qualified_assessment_establish_vortex_picture
    (framework : CorrelatedExcitationFramework T)
    (trial : framework.EstablishedBackflowTrial)
    (assessment : framework.VortexInterpretationAssessment) :
    framework.EstablishedQualifiedVortexInterpretation :=
  ⟨trial, assessment trial⟩

/-! ## Diffraction input and correlation approximations -/

def EstablishedDiffractionDataScope
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.twoBodyCorrelationTakenFromDiffractionAt
      framework.twoBodyData framework.structureFactor
        framework.helium framework.rotonRegime ∧
    framework.structureFactorNormalizationAdjustedAt
        framework.structureFactor framework.helium framework.rotonRegime ∧
      framework.lowMomentumStructureFactorExtrapolatedToZeroTemperatureAt
          framework.structureFactor framework.helium framework.phononRegime ∧
        framework.largeMomentumStructureFactorUncertainAt
            framework.structureFactor framework.helium
              framework.highMomentumRegime ∧
          framework.integralsDesignedInsensitiveToLargeMomentumDataAt
              framework.structureFactor framework.helium
                framework.rotonRegime ∧
            framework.exactThreeBodyCorrelationUnavailableAt
              framework.helium framework.rotonRegime

def EstablishedCorrelationIdentityScope
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.zeroTemperaturePairCountingIdentityDerivedAt
      framework.twoBodyData framework.helium framework.rotonRegime ∧
    framework.zeroTemperatureThreeBodyIdentityUsedAt
        framework.threeBodyApproximation framework.helium
          framework.rotonRegime ∧
      ¬framework.rigorousProofOfThreeBodyIdentityAvailableAt
          framework.threeBodyApproximation framework.helium
            framework.rotonRegime ∧
        framework.threeBodyIdentityHasCorrectShortAndLongDistanceLimitsAt
          framework.threeBodyApproximation framework.helium
            framework.rotonRegime

def KirkwoodCorrectionOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.kirkwoodThreeBodyApproximationUsedAt
      framework.threeBodyApproximation framework.twoBodyData
        framework.helium framework.rotonRegime ∧
    framework.exactKirkwoodErrorExpressionDerivedAt
        framework.correctedThreeBodyData framework.threeBodyApproximation
          framework.helium framework.rotonRegime ∧
      framework.kirkwoodErrorCorrectionEstimatedAt
          framework.correctedThreeBodyData framework.threeBodyApproximation
            framework.helium framework.rotonRegime ∧
        framework.residualThreeBodyUncertaintyNegligibleForGapAt
          framework.correctedThreeBodyData framework.helium
            framework.rotonRegime

def KirkwoodCorrectionCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedDiffractionDataScope →
    framework.EstablishedCorrelationIdentityScope →
      framework.KirkwoodCorrectionOutput

def EstablishedKirkwoodCorrection
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedDiffractionDataScope ∧
    framework.EstablishedCorrelationIdentityScope ∧
      framework.KirkwoodCorrectionOutput

theorem diffraction_and_identity_inputs_establish_kirkwood_correction
    (framework : CorrelatedExcitationFramework T)
    (dataScope : framework.EstablishedDiffractionDataScope)
    (identityScope : framework.EstablishedCorrelationIdentityScope)
    (calculation : framework.KirkwoodCorrectionCalculation) :
    framework.EstablishedKirkwoodCorrection :=
  ⟨dataScope, identityScope, calculation dataScope identityScope⟩

def CorrelationRemainderOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.lowOrderIntegralMethodsComparedAt
      framework.correctedThreeBodyData framework.helium
        framework.rotonRegime ∧
    framework.higherCorrelationTermsEstimatedOrOmittedAt
        framework.higherCorrelationEstimate framework.helium
          framework.rotonRegime ∧
      framework.numericalIntegralsEvaluatedAt
          framework.twoBodyData framework.correctedThreeBodyData
            framework.higherCorrelationEstimate framework.helium
              framework.rotonRegime ∧
        framework.integralApproximationUncertaintyRetainedAt
          framework.higherCorrelationEstimate framework.helium
            framework.rotonRegime

def CorrelationRemainderCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedKirkwoodCorrection →
    framework.CorrelationRemainderOutput

def EstablishedControlledCorrelationInputs
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedKirkwoodCorrection ∧
    framework.CorrelationRemainderOutput

theorem corrected_kirkwood_input_establishes_controlled_correlation_integrals
    (framework : CorrelatedExcitationFramework T)
    (kirkwood : framework.EstablishedKirkwoodCorrection)
    (calculation : framework.CorrelationRemainderCalculation) :
    framework.EstablishedControlledCorrelationInputs :=
  ⟨kirkwood, calculation kirkwood⟩

/-! ## Separate norm, numerator, quotient, and optimization routes -/

def ImprovedNormOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.improvedTrialNormWeightCalculatedAt
      framework.improvedNormWeight framework.improvedTrial
        framework.groundState framework.correctedThreeBodyData
          framework.helium framework.rotonRegime ∧
    framework.improvedTrialNormWeightNonzeroAt
      framework.improvedNormWeight framework.improvedTrial
        framework.helium framework.rotonRegime

def ImprovedNormCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedBackflowTrial →
    framework.EstablishedControlledCorrelationInputs →
      framework.ImprovedNormOutput

def EstablishedImprovedNorm
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedBackflowTrial ∧
    framework.EstablishedControlledCorrelationInputs ∧
      framework.ImprovedNormOutput

theorem backflow_and_correlations_establish_nonzero_norm
    (framework : CorrelatedExcitationFramework T)
    (trial : framework.EstablishedBackflowTrial)
    (correlations : framework.EstablishedControlledCorrelationInputs)
    (calculation : framework.ImprovedNormCalculation) :
    framework.EstablishedImprovedNorm :=
  ⟨trial, correlations, calculation trial correlations⟩

def ImprovedNumeratorOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.improvedEnergyNumeratorCalculatedAt
    framework.improvedEnergyNumerator framework.improvedTrial
      framework.groundState framework.correctedThreeBodyData
        framework.helium framework.rotonRegime

def ImprovedNumeratorCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedBackflowTrial →
    framework.EstablishedControlledCorrelationInputs →
      framework.ImprovedNumeratorOutput

def EstablishedImprovedNumerator
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedBackflowTrial ∧
    framework.EstablishedControlledCorrelationInputs ∧
      framework.ImprovedNumeratorOutput

theorem backflow_and_correlations_establish_energy_numerator
    (framework : CorrelatedExcitationFramework T)
    (trial : framework.EstablishedBackflowTrial)
    (correlations : framework.EstablishedControlledCorrelationInputs)
    (calculation : framework.ImprovedNumeratorCalculation) :
    framework.EstablishedImprovedNumerator :=
  ⟨trial, correlations, calculation trial correlations⟩

def ImprovedVariationalOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.improvedTrialEnergyExpectationIsNumeratorOverNormAt
      framework.trialEnergy framework.improvedEnergyNumerator
        framework.improvedNormWeight framework.improvedTrial
          framework.groundState framework.correctedThreeBodyData
            framework.helium framework.rotonRegime ∧
    framework.lowestExcitationEnergySelectedAt
        framework.lowestSectorEnergy framework.selectedMomentum
          framework.helium framework.rotonRegime ∧
      framework.improvedTrialEnergyUpperBoundsLowestExcitationAt
        framework.trialEnergy framework.lowestSectorEnergy
          framework.selectedMomentum framework.helium framework.rotonRegime ∧
        framework.EquationSixtyOneFormulaPackageAt

def ImprovedVariationalCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedImprovedNorm →
    framework.EstablishedImprovedNumerator →
      framework.ImprovedVariationalOutput

def EstablishedImprovedVariationalSpectrum
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedImprovedNorm ∧
    framework.EstablishedImprovedNumerator ∧
      framework.ImprovedVariationalOutput

theorem norm_numerator_and_variational_calculation_establish_improved_spectrum
    (framework : CorrelatedExcitationFramework T)
    (norm : framework.EstablishedImprovedNorm)
    (numerator : framework.EstablishedImprovedNumerator)
    (calculation : framework.ImprovedVariationalCalculation) :
    framework.EstablishedImprovedVariationalSpectrum :=
  ⟨norm, numerator, calculation norm numerator⟩

theorem established_improved_spectrum_retains_equation_sixty_one_formula_package
    (framework : CorrelatedExcitationFramework T)
    (spectrum : framework.EstablishedImprovedVariationalSpectrum) :
    framework.EquationSixtyOneFormulaPackageAt := by
  rcases spectrum with ⟨_norm, _numerator, output⟩
  rcases output with ⟨_quotient, _selected, _upperBound, formula⟩
  exact formula

def OptimizedGapOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.returnFlowStrengthOptimizedAt
      framework.returnFlowStrength framework.trialEnergy
        framework.helium framework.rotonRegime ∧
    framework.optimizedStrengthNearClassicalCurrentValueAt
        framework.returnFlowStrength framework.helium framework.rotonRegime ∧
      framework.improvedRotonMomentumCalculatedAt
          framework.improvedRotonMomentum framework.improvedTrialSpectrum
            framework.helium framework.rotonRegime ∧
        framework.improvedGapCalculatedAsElevenPointFiveKelvinAt
          framework.improvedRotonGap framework.helium framework.rotonRegime ∧
          framework.EquationSixtyThreeFormulaPackageAt

def OptimizedGapCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedImprovedVariationalSpectrum →
    framework.OptimizedGapOutput

def EstablishedOptimizedRotonGap
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedImprovedVariationalSpectrum ∧
    framework.OptimizedGapOutput

theorem variational_spectrum_and_optimization_establish_roton_gap
    (framework : CorrelatedExcitationFramework T)
    (spectrum : framework.EstablishedImprovedVariationalSpectrum)
    (calculation : framework.OptimizedGapCalculation) :
    framework.EstablishedOptimizedRotonGap :=
  ⟨spectrum, calculation spectrum⟩

theorem established_optimized_gap_retains_equation_sixty_three_formula_package
    (framework : CorrelatedExcitationFramework T)
    (gap : framework.EstablishedOptimizedRotonGap) :
    framework.EquationSixtyThreeFormulaPackageAt := by
  rcases gap with ⟨_spectrum, output⟩
  rcases output with
    ⟨_optimized, _nearClassical, _momentum, _gap, formula⟩
  exact formula

/-! ## Regime, accuracy, and thermodynamic scope -/

def MomentumRegimeOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.improvedSpectrumNumericallyEvaluatedOnlyAboveMinimumMomentumAt
      framework.improvedTrialSpectrum framework.helium
        framework.selectedMomentumRegime ∧
    framework.improvedTrialReducesToExactPhononAtSmallMomentumAt
        framework.improvedTrial framework.helium framework.phononRegime ∧
      framework.highMomentumSingleModeAboveTwoExcitationStateAt
          framework.improvedTrial framework.twoExcitationState
            framework.helium framework.highMomentumRegime ∧
        ¬framework.highMomentumComputedBranchAcceptedAsLowestSpectrumAt
            framework.trialEnergy framework.helium
              framework.highMomentumRegime ∧
          framework.linearizedBackflowReturnsTowardSimpleSpectrumAtHighMomentumAt
              framework.improvedTrialSpectrum framework.simpleTrialSpectrum
                framework.helium framework.highMomentumRegime ∧
            framework.nonlinearBackflowHighMomentumReductionConjecturedAt
                framework.improvedTrialSpectrum framework.helium
                  framework.highMomentumRegime ∧
              ¬framework.nonlinearHighMomentumSpectrumCalculatedAt
                framework.improvedTrialSpectrum framework.helium
                  framework.highMomentumRegime

def MomentumRegimeAssessment
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedOptimizedRotonGap → framework.MomentumRegimeOutput

def EstablishedMomentumRegimeScope
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedOptimizedRotonGap ∧ framework.MomentumRegimeOutput

theorem optimized_spectrum_and_regime_assessment_establish_momentum_scope
    (framework : CorrelatedExcitationFramework T)
    (gap : framework.EstablishedOptimizedRotonGap)
    (assessment : framework.MomentumRegimeAssessment) :
    framework.EstablishedMomentumRegimeScope :=
  ⟨gap, assessment gap⟩

def AccuracyAssessmentOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.threeBodyGapErrorEstimatedAt
      framework.threeBodyGapError framework.helium framework.rotonRegime ∧
    framework.fourBodyGapErrorEstimatedAt
        framework.fourBodyGapError framework.helium framework.rotonRegime ∧
      framework.largeMomentumDataGapErrorEstimatedAt
          framework.largeMomentumDataGapError framework.helium
            framework.rotonRegime ∧
        framework.combinedGapUncertaintyEstimatedAt
            framework.combinedGapError framework.helium framework.rotonRegime ∧
          framework.improvedGapEstimatedBetweenTenPointNineAndTwelvePointOneAt
              framework.improvedRotonGap framework.helium
                framework.rotonRegime ∧
            ¬framework.goodVariationalEnergyGuaranteesAllObservablesAccurateAt
                framework.improvedTrial framework.helium
                  framework.rotonRegime ∧
              framework.improvedWaveFunctionJudgedReasonablePhysicalDescriptionAt
                framework.improvedTrial framework.helium
                  framework.rotonRegime

def AccuracyAssessmentCalculation
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedControlledCorrelationInputs →
    framework.EstablishedOptimizedRotonGap →
      framework.AccuracyAssessmentOutput

def EstablishedAccuracyAssessment
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedControlledCorrelationInputs ∧
    framework.EstablishedOptimizedRotonGap ∧
      framework.AccuracyAssessmentOutput

theorem correlations_gap_and_error_budget_establish_accuracy_scope
    (framework : CorrelatedExcitationFramework T)
    (correlations : framework.EstablishedControlledCorrelationInputs)
    (gap : framework.EstablishedOptimizedRotonGap)
    (assessment : framework.AccuracyAssessmentCalculation) :
    framework.EstablishedAccuracyAssessment :=
  ⟨correlations, gap, assessment correlations gap⟩

def ThermodynamicScopeOutput
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.improvedSpectrumRotonCurvatureTooSmallAt
      framework.improvedTrialSpectrum framework.helium framework.rotonRegime ∧
    framework.phononRotonHumpLowerThanNaiveLandauAt
        framework.improvedTrialSpectrum framework.landauSpectrum
          framework.helium framework.rotonRegime ∧
      framework.independentExcitationGasBreaksAtHighPopulationAt
          framework.improvedTrialSpectrum framework.helium
            framework.rotonRegime ∧
        framework.spectrumCorrectionsExpectedToImproveThermodynamicsAt
          framework.improvedTrialSpectrum framework.helium
            framework.rotonRegime

def ThermodynamicScopeAssessment
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedOptimizedRotonGap →
    framework.EstablishedMomentumRegimeScope →
      framework.ThermodynamicScopeOutput

def EstablishedThermodynamicScope
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedOptimizedRotonGap ∧
    framework.EstablishedMomentumRegimeScope ∧
      framework.ThermodynamicScopeOutput

theorem optimized_gap_and_regime_scope_establish_thermodynamic_qualification
    (framework : CorrelatedExcitationFramework T)
    (gap : framework.EstablishedOptimizedRotonGap)
    (regime : framework.EstablishedMomentumRegimeScope)
    (assessment : framework.ThermodynamicScopeAssessment) :
    framework.EstablishedThermodynamicScope :=
  ⟨gap, regime, assessment gap regime⟩

def CompleteScopedResult
    (framework : CorrelatedExcitationFramework T) : Prop :=
  framework.EstablishedSimpleTrialBenchmark ∧
    framework.EstablishedLocalizedPacketDiagnosis ∧
      framework.EstablishedReturnFlowMechanism ∧
        framework.EstablishedBackflowTrial ∧
          framework.EstablishedQualifiedVortexInterpretation ∧
            framework.EstablishedDiffractionDataScope ∧
              framework.EstablishedCorrelationIdentityScope ∧
                framework.EstablishedControlledCorrelationInputs ∧
                  framework.EstablishedImprovedVariationalSpectrum ∧
                    framework.EstablishedOptimizedRotonGap ∧
                      framework.EstablishedMomentumRegimeScope ∧
                        framework.EstablishedAccuracyAssessment ∧
                          framework.EstablishedThermodynamicScope

theorem all_routes_establish_complete_scoped_result
    (framework : CorrelatedExcitationFramework T)
    (simple : framework.EstablishedSimpleTrialBenchmark)
    (packet : framework.EstablishedLocalizedPacketDiagnosis)
    (mechanism : framework.EstablishedReturnFlowMechanism)
    (trial : framework.EstablishedBackflowTrial)
    (vortex : framework.EstablishedQualifiedVortexInterpretation)
    (dataScope : framework.EstablishedDiffractionDataScope)
    (identityScope : framework.EstablishedCorrelationIdentityScope)
    (correlations : framework.EstablishedControlledCorrelationInputs)
    (spectrum : framework.EstablishedImprovedVariationalSpectrum)
    (gap : framework.EstablishedOptimizedRotonGap)
    (regime : framework.EstablishedMomentumRegimeScope)
    (accuracy : framework.EstablishedAccuracyAssessment)
    (thermodynamics : framework.EstablishedThermodynamicScope) :
    framework.CompleteScopedResult :=
  ⟨simple, packet, mechanism, trial, vortex, dataScope, identityScope,
    correlations, spectrum, gap, regime, accuracy, thermodynamics⟩

/-! ## Shared momentum-resolved variational adapter -/

def toMomentumResolvedVariationalBoundContext
    (framework : CorrelatedExcitationFramework T) :
    MomentumResolvedVariationalBoundContext
      T.Description T.Liquid T.State T.Momentum T.Mode T.NormWeight
        T.EnergyNumerator T.Energy T.Regime where
  selectedDescription := framework.description
  selectedSystem := framework.helium
  selectedGroundState := framework.groundState
  selectedMomentum := framework.selectedMomentum
  selectedDensityMode := framework.densityMode
  selectedTrialState := framework.improvedTrial
  selectedNormWeight := framework.improvedNormWeight
  selectedEnergyNumerator := framework.improvedEnergyNumerator
  selectedTrialEnergy := framework.trialEnergy
  selectedLowestSectorEnergy := framework.lowestSectorEnergy
  selectedRegime := framework.rotonRegime
  descriptionValidAt := framework.descriptionValidAt
  descriptionModelsSystemAt := framework.descriptionModelsLiquidAt
  groundStateSelectedAt := framework.groundStateSelectedAt
  nonzeroMomentumSelectedAt := framework.nonzeroMomentumSelectedAt
  densityModeSelectedAt := framework.densityModeSelectedAt
  trialStateConstructedByDensityModeAt :=
    fun trial mode ground momentum liquid regime =>
      framework.improvedTrialConstructedAt
          trial ground framework.returnFlow framework.returnFlowStrength
            liquid regime ∧
        mode = framework.densityMode ∧ momentum = framework.selectedMomentum
  trialStateNonzeroAt := framework.improvedTrialNonzeroAt
  trialStateNormalizedAt := framework.improvedTrialNormalizedAt
  trialStateOrthogonalToGroundStateAt :=
    framework.improvedTrialOrthogonalToGroundStateAt
  trialStateCarriesMomentumAt :=
    framework.improvedTrialCarriesSelectedMomentumAt
  trialStateAdmissibleInMomentumSectorAt :=
    framework.improvedTrialAdmissibleAtSelectedMomentumAt
  trialNormWeightCalculatedAt :=
    fun normWeight trial liquid regime =>
      framework.improvedTrialNormWeightCalculatedAt
        normWeight trial framework.groundState
          framework.correctedThreeBodyData liquid regime
  trialNormWeightNonzeroAt := framework.improvedTrialNormWeightNonzeroAt
  energyNumeratorCalculatedAt :=
    fun numerator trial ground liquid regime =>
      framework.improvedEnergyNumeratorCalculatedAt
        numerator trial ground framework.correctedThreeBodyData liquid regime
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun energy numerator normWeight trial ground liquid regime =>
      framework.improvedTrialEnergyExpectationIsNumeratorOverNormAt
        energy numerator normWeight trial ground
          framework.correctedThreeBodyData liquid regime
  lowestExcitationEnergySelectedAt :=
    framework.lowestExcitationEnergySelectedAt
  trialEnergyUpperBoundsLowestExcitationAt :=
    framework.improvedTrialEnergyUpperBoundsLowestExcitationAt
  trialEnergyEqualsLowestExcitationAt :=
    framework.improvedTrialEnergyEqualsExactSectorMinimumAt
  singleModeSaturatesSelectedResponseAt :=
    framework.improvedSingleModeSaturatesDensityResponseAt

def sharedVariationalModel
    (framework : CorrelatedExcitationFramework T) :
    MomentumResolvedVariationalModel
      T.Description T.Liquid T.State T.Momentum T.Mode T.NormWeight
        T.EnergyNumerator T.Energy T.Regime :=
  framework.toMomentumResolvedVariationalBoundContext.selectedModel

theorem momentum_resolved_variational_model_retains_paper_semantics
    (framework : CorrelatedExcitationFramework T) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.SelectedMomentumResolvedVariationalSemanticsAt
        framework.sharedVariationalModel :=
  rfl

theorem paper_inputs_make_shared_ground_state_momentum_setup
    (framework : CorrelatedExcitationFramework T)
    (setup : framework.VariationalGroundStateMomentumSetup) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.GroundStateMomentumSetupAt framework.sharedVariationalModel :=
  ⟨rfl, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
    setup.2.2.2.2⟩

def toMomentumResolvedVariationalInterpretation
    (framework : CorrelatedExcitationFramework T) :
    MomentumResolvedVariationalInterpretation
      FeynmanCohenTheory FeynmanCohenWorld
        T.Description T.Liquid T.State T.Momentum T.Mode T.NormWeight
          T.EnergyNumerator T.Energy T.Regime where
  theoryUsesMomentumResolvedVariationalModel :=
    framework.theoryUsesSharedVariationalModelAt
  momentumResolvedVariationalModelRepresentsWorld :=
    framework.sharedVariationalModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

/-!
The source relation preserves the dependent refinement: the inherited
density-mode benchmark is diagnosed through its localized-current failure,
the return flow is symmetrized and linearized, controlled correlation inputs
enter separate norm and numerator calculations, and their quotient is used
in the sectorwise variational comparison.
-/
def feynmanCohenMomentumResolvedVariationalDerivationObtains
    (framework : CorrelatedExcitationFramework T) :
    FeynmanCohenMomentumResolvedVariationalDerivation -> Prop
  | .symmetrizedLinearizedBackflowWithControlledCorrelationQuotient =>
      framework.EstablishedBackflowTrial ∧
        framework.EstablishedControlledCorrelationInputs ∧
          framework.ImprovedNormCalculation ∧
            framework.ImprovedNumeratorCalculation ∧
              framework.ImprovedVariationalCalculation

/-!
The paper-local backflow and correlation calculations make the shared route
applicable directly. No established improved spectrum or shared endpoint is a
premise.
-/
theorem feynman_cohen_source_inputs_make_shared_variational_route_applicable
    (framework : CorrelatedExcitationFramework T)
    (trial : framework.EstablishedBackflowTrial)
    (correlations : framework.EstablishedControlledCorrelationInputs)
    (normCalculation : framework.ImprovedNormCalculation)
    (numeratorCalculation : framework.ImprovedNumeratorCalculation)
    (variationalCalculation : framework.ImprovedVariationalCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel := by
  have normOutput : framework.ImprovedNormOutput :=
    normCalculation trial correlations
  have numeratorOutput : framework.ImprovedNumeratorOutput :=
    numeratorCalculation trial correlations
  have normStage : framework.EstablishedImprovedNorm :=
    ⟨trial, correlations, normOutput⟩
  have numeratorStage : framework.EstablishedImprovedNumerator :=
    ⟨trial, correlations, numeratorOutput⟩
  have variationalOutput : framework.ImprovedVariationalOutput :=
    variationalCalculation normStage numeratorStage
  rcases normOutput with ⟨normCalculated, normNonzero⟩
  have numeratorCalculated := numeratorOutput
  rcases variationalOutput with
    ⟨quotientCalculated, lowestSelected, upperBound, _formula⟩
  rcases trial with ⟨mechanism, trialOutput⟩
  rcases mechanism with ⟨packet, _returnFlowOutput⟩
  rcases packet with ⟨simple, _packetOutput⟩
  rcases simple with ⟨landau, setup, _simpleOutput⟩
  rcases landau with ⟨valid, models, _landauOutput⟩
  rcases setup with
    ⟨ground, nonzeroMomentum, modeSelected, _periodicBoundary⟩
  rcases trialOutput with
    ⟨_exactTrial, _symmetrized, _linearized, _linearizationEstimate,
      constructed, nonzero, normalized, orthogonal, carriesMomentum,
      admissible⟩
  have sharedSetup :
      framework.toMomentumResolvedVariationalBoundContext
        |>.GroundStateMomentumSetupAt framework.sharedVariationalModel :=
    framework.paper_inputs_make_shared_ground_state_momentum_setup
      ⟨valid, models, ground, nonzeroMomentum, modeSelected⟩
  have construction :
      framework.toMomentumResolvedVariationalBoundContext
        |>.DensityModeTrialCalculationAt framework.sharedVariationalModel := by
    intro _
    exact
      ⟨⟨constructed, rfl, rfl⟩, nonzero, normalized, orthogonal,
        carriesMomentum, admissible⟩
  have normShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialNormWeightCalculationAt framework.sharedVariationalModel := by
    intro _ _
    exact ⟨normCalculated, normNonzero⟩
  have numeratorShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EnergyNumeratorCalculationAt framework.sharedVariationalModel := by
    intro _ _
    exact numeratorCalculated
  have quotientShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialEnergyQuotientCalculationAt
          framework.sharedVariationalModel := by
    intro _ _ _ _ _
    exact quotientCalculated
  have comparisonShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.VariationalComparisonAt framework.sharedVariationalModel := by
    intro _ _ _ _
    exact upperBound
  let shared := framework.toMomentumResolvedVariationalBoundContext
  exact
    shared.setup_and_calculations_make_variational_route_applicable
      framework.momentum_resolved_variational_model_retains_paper_semantics
        sharedSetup construction normShared numeratorShared quotientShared
          lowestSelected comparisonShared

/-- The dependent source inputs realize the ordinary structural explanation. -/
theorem feynman_cohen_source_inputs_realize_structural_sector_bound_explanation
    (framework : CorrelatedExcitationFramework T)
    (trial : framework.EstablishedBackflowTrial)
    (correlations : framework.EstablishedControlledCorrelationInputs)
    (normCalculation : framework.ImprovedNormCalculation)
    (numeratorCalculation : framework.ImprovedNumeratorCalculation)
    (variationalCalculation : framework.ImprovedVariationalCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.applicable_route_realizes_structural_momentum_sector_energy_upper_bound
      (framework
        |>.feynman_cohen_source_inputs_make_shared_variational_route_applicable
          trial correlations normCalculation numeratorCalculation
            variationalCalculation)

/-!
The dependent source inputs realize the source-sensitive explanation carrying
the symmetrized, linearized backflow/correlation derivation identity.
-/
theorem
    symmetrized_linearized_backflow_with_controlled_correlations_realizes_source_structural_sector_bound_explanation
    (framework : CorrelatedExcitationFramework T)
    (trial : framework.EstablishedBackflowTrial)
    (correlations : framework.EstablishedControlledCorrelationInputs)
    (normCalculation : framework.ImprovedNormCalculation)
    (numeratorCalculation : framework.ImprovedNumeratorCalculation)
    (variationalCalculation : framework.ImprovedVariationalCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel
          .symmetrizedLinearizedBackflowWithControlledCorrelationQuotient
            framework.feynmanCohenMomentumResolvedVariationalDerivationObtains :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.source_derivation_and_applicable_route_realize_source_structural_momentum_sector_energy_upper_bound_explanation
      .symmetrizedLinearizedBackflowWithControlledCorrelationQuotient
        framework.feynmanCohenMomentumResolvedVariationalDerivationObtains
          ⟨trial, correlations, normCalculation, numeratorCalculation,
            variationalCalculation⟩
          (framework
            |>.feynman_cohen_source_inputs_make_shared_variational_route_applicable
              trial correlations normCalculation numeratorCalculation
                variationalCalculation)

/--
The shared adapter consumes direct paper-local outputs. It does not recover or
replay any calculation contract from an established paper result.
-/
theorem improved_spectrum_realizes_shared_momentum_bound
    (framework : CorrelatedExcitationFramework T)
    (spectrum : framework.EstablishedImprovedVariationalSpectrum) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.EstablishedMomentumResolvedVariationalBoundAt
        framework.sharedVariationalModel := by
  rcases spectrum with ⟨normStage, numeratorStage, variational⟩
  rcases normStage with ⟨backflow, _, normCalculated, normNonzero⟩
  rcases numeratorStage with ⟨_, _, numeratorCalculated⟩
  rcases variational with
    ⟨quotientCalculated, lowestSelected, upperBound, _formula⟩
  rcases backflow with ⟨mechanism, trialOutput⟩
  rcases mechanism with ⟨packet, _⟩
  rcases packet with ⟨simple, _⟩
  rcases simple with ⟨landau, setup, _⟩
  rcases landau with ⟨valid, models, _⟩
  rcases setup with ⟨ground, nonzeroMomentum, modeSelected, _⟩
  rcases trialOutput with
    ⟨_, _, _, _, constructed, nonzero, normalized, orthogonal,
      carriesMomentum, admissible⟩
  have sharedSetup :
      framework.toMomentumResolvedVariationalBoundContext
        |>.GroundStateMomentumSetupAt framework.sharedVariationalModel :=
    framework.paper_inputs_make_shared_ground_state_momentum_setup
      ⟨valid, models, ground, nonzeroMomentum, modeSelected⟩
  have construction :
      framework.toMomentumResolvedVariationalBoundContext
        |>.DensityModeTrialCalculationAt framework.sharedVariationalModel := by
    intro _
    exact
      ⟨⟨constructed, rfl, rfl⟩, nonzero, normalized, orthogonal,
        carriesMomentum, admissible⟩
  have normCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialNormWeightCalculationAt framework.sharedVariationalModel := by
    intro _ _
    exact ⟨normCalculated, normNonzero⟩
  have numeratorCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EnergyNumeratorCalculationAt framework.sharedVariationalModel := by
    intro _ _
    exact numeratorCalculated
  have quotientCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialEnergyQuotientCalculationAt framework.sharedVariationalModel := by
    intro _ _ _ _ _
    exact quotientCalculated
  have comparison :
      framework.toMomentumResolvedVariationalBoundContext
        |>.VariationalComparisonAt framework.sharedVariationalModel := by
    intro _ _ _ _
    exact upperBound
  let shared := framework.toMomentumResolvedVariationalBoundContext
  have applicable :
      shared.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel :=
    shared.setup_and_calculations_make_variational_route_applicable
      framework.momentum_resolved_variational_model_retains_paper_semantics
        sharedSetup construction normCalculation numeratorCalculation
          quotientCalculation lowestSelected comparison
  exact
    shared.applicable_route_establishes_momentum_resolved_variational_bound
      applicable

theorem improved_spectrum_exhibits_nonvacuous_shared_momentum_bound
    (framework : CorrelatedExcitationFramework T)
    (spectrum : framework.EstablishedImprovedVariationalSpectrum) :
    framework.sharedVariationalModel
      |>.NonvacuousMomentumResolvedVariationalBoundAt :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.established_bound_exhibits_nonvacuous_momentum_resolved_route
      (framework.improved_spectrum_realizes_shared_momentum_bound spectrum)

theorem variational_model_inputs_establish_shared_grounding
    (framework : CorrelatedExcitationFramework T)
    (setup : framework.VariationalGroundStateMomentumSetup)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .correlatedReturnFlowTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .correlatedReturnFlowTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundingAt
        framework.toMomentumResolvedVariationalInterpretation
          .correlatedReturnFlowTheory .liquidHeliumFour
            framework.sharedVariationalModel := by
  apply
    framework.toMomentumResolvedVariationalBoundContext
      |>.theory_model_inputs_establish_grounding
        framework.toMomentumResolvedVariationalInterpretation
  · exact framework.momentum_resolved_variational_model_retains_paper_semantics
  · exact framework.paper_inputs_make_shared_ground_state_momentum_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem established_spectrum_and_model_inputs_establish_grounded_shared_bound
    (framework : CorrelatedExcitationFramework T)
    (established :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EstablishedMomentumResolvedVariationalBoundAt
          framework.sharedVariationalModel)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .correlatedReturnFlowTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .correlatedReturnFlowTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        framework.toMomentumResolvedVariationalInterpretation
          .correlatedReturnFlowTheory .liquidHeliumFour
            framework.sharedVariationalModel :=
  let shared := framework.toMomentumResolvedVariationalBoundContext
  let sharedSetup :=
    shared.established_bound_exposes_ground_state_momentum_setup established
  have paperSetup : framework.VariationalGroundStateMomentumSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1, sharedSetup.2.2.2.1,
      sharedSetup.2.2.2.2.1, sharedSetup.2.2.2.2.2⟩
  shared.established_bound_and_grounding_establish_grounded_result
    framework.toMomentumResolvedVariationalInterpretation established
      (framework.variational_model_inputs_establish_shared_grounding
        paperSetup theoryUse worldRepresentation theoryTransfer worldTransfer)

theorem improved_spectrum_and_model_inputs_establish_grounded_shared_bound
    (framework : CorrelatedExcitationFramework T)
    (spectrum : framework.EstablishedImprovedVariationalSpectrum)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .correlatedReturnFlowTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .correlatedReturnFlowTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        framework.toMomentumResolvedVariationalInterpretation
          .correlatedReturnFlowTheory .liquidHeliumFour
            framework.sharedVariationalModel :=
  framework.established_spectrum_and_model_inputs_establish_grounded_shared_bound
    (framework.improved_spectrum_realizes_shared_momentum_bound spectrum)
      theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_feynman_cohen_bound_transfers_every_shared_claim
    (framework : CorrelatedExcitationFramework T)
    (spectrum : framework.EstablishedImprovedVariationalSpectrum)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .correlatedReturnFlowTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .correlatedReturnFlowTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    ∀ claim,
      (framework.toMomentumResolvedVariationalBoundContext
        |>.toTheoryModelContext
          framework.toMomentumResolvedVariationalInterpretation).theoryEntails
            (MomentumResolvedVariationalBoundContext.theoryAt
              FeynmanCohenTheory.correlatedReturnFlowTheory
                framework.sharedVariationalModel)
            claim () ∧
        (framework.toMomentumResolvedVariationalBoundContext
          |>.toTheoryModelContext
            framework.toMomentumResolvedVariationalInterpretation).trueIn
              (MomentumResolvedVariationalBoundContext.worldAt
                FeynmanCohenWorld.liquidHeliumFour
                  framework.sharedVariationalModel)
              claim () :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.grounded_bound_transfers_every_claim_to_theory_and_world
      (framework.improved_spectrum_and_model_inputs_establish_grounded_shared_bound
        spectrum theoryUse worldRepresentation theoryTransfer worldTransfer)

/-! ## Protected distinctions and countermodels -/

namespace Countermodels
structure ReducedExcitationEnergyReadout where
  phononTrialEnergyValue : Real
  phononExactEnergyValue : Real
  rotonTrialEnergyValue : Real
  rotonExactEnergyValue : Real
  calculatedHighMomentumEnergyValue : Real
  lowestHighMomentumEnergyValue : Real
  estimatedRotonGapValue : Real
  reportedLowerGapBoundValue : Real
  reportedUpperGapBoundValue : Real
  densityResponseSaturationResidualValue : Real
  otherObservableResidualValue : Real
  waveFunctionPlausibilityResidualValue : Real

def ReducedExcitationEnergyReadout.HasExactPhononLimit
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.phononTrialEnergyValue = readout.phononExactEnergyValue

def ReducedExcitationEnergyReadout.HasExactRotonEnergy
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.rotonTrialEnergyValue = readout.rotonExactEnergyValue

def ReducedExcitationEnergyReadout.HasVariationalRotonUpperBound
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.rotonExactEnergyValue ≤ readout.rotonTrialEnergyValue

def ReducedExcitationEnergyReadout.HasCalculatedHighMomentumBranch
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  0 < readout.calculatedHighMomentumEnergyValue

def ReducedExcitationEnergyReadout.HasLowestHighMomentumBranch
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.calculatedHighMomentumEnergyValue =
    readout.lowestHighMomentumEnergyValue

def ReducedExcitationEnergyReadout.HasReportedRotonGapInterval
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.reportedLowerGapBoundValue ≤ readout.estimatedRotonGapValue ∧
    readout.estimatedRotonGapValue ≤ readout.reportedUpperGapBoundValue ∧
      readout.reportedLowerGapBoundValue <
        readout.reportedUpperGapBoundValue

def ReducedExcitationEnergyReadout.HasAccurateAllObservables
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.otherObservableResidualValue = 0

def ReducedExcitationEnergyReadout.HasPhysicallyReasonableTrialState
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.waveFunctionPlausibilityResidualValue = 0

def ReducedExcitationEnergyReadout.HasSingleModeSaturation
    (readout : ReducedExcitationEnergyReadout) : Prop :=
  readout.densityResponseSaturationResidualValue = 0

noncomputable def controlledRotonEstimateWithoutExactSpectrum :
    ReducedExcitationEnergyReadout where
  phononTrialEnergyValue := 1
  phononExactEnergyValue := 1
  rotonTrialEnergyValue := 12
  rotonExactEnergyValue := 11
  calculatedHighMomentumEnergyValue := 2
  lowestHighMomentumEnergyValue := 1
  estimatedRotonGapValue := (23 : Real) / 2
  reportedLowerGapBoundValue := (109 : Real) / 10
  reportedUpperGapBoundValue := (121 : Real) / 10
  densityResponseSaturationResidualValue := 1
  otherObservableResidualValue := 1
  waveFunctionPlausibilityResidualValue := 0

theorem simple_phonon_exactness_does_not_supply_roton_exactness :
    controlledRotonEstimateWithoutExactSpectrum.HasExactPhononLimit ∧
      ¬controlledRotonEstimateWithoutExactSpectrum.HasExactRotonEnergy := by
  norm_num [
    ReducedExcitationEnergyReadout.HasExactPhononLimit,
    ReducedExcitationEnergyReadout.HasExactRotonEnergy,
    controlledRotonEstimateWithoutExactSpectrum]

theorem variational_upper_bound_does_not_supply_exact_sector_energy :
    controlledRotonEstimateWithoutExactSpectrum.HasVariationalRotonUpperBound ∧
      ¬controlledRotonEstimateWithoutExactSpectrum.HasExactRotonEnergy := by
  norm_num [
    ReducedExcitationEnergyReadout.HasVariationalRotonUpperBound,
    ReducedExcitationEnergyReadout.HasExactRotonEnergy,
    controlledRotonEstimateWithoutExactSpectrum]

structure ReducedThreeBodyCorrelationReadout where
  shortDistanceIdentityResidualValue : Real
  longDistanceIdentityResidualValue : Real
  intermediateIdentityResidualValue : Real
  measuredPairCorrelationResidualValue : Real
  exactThreeBodyCorrelationResidualValue : Real

def ReducedThreeBodyCorrelationReadout.HasCorrectKirkwoodLimits
    (readout : ReducedThreeBodyCorrelationReadout) : Prop :=
  readout.shortDistanceIdentityResidualValue = 0 ∧
    readout.longDistanceIdentityResidualValue = 0

def ReducedThreeBodyCorrelationReadout.HasRigorousThreeBodyIdentity
    (readout : ReducedThreeBodyCorrelationReadout) : Prop :=
  readout.intermediateIdentityResidualValue = 0

def ReducedThreeBodyCorrelationReadout.HasMeasuredPairDiffractionData
    (readout : ReducedThreeBodyCorrelationReadout) : Prop :=
  readout.measuredPairCorrelationResidualValue = 0

def ReducedThreeBodyCorrelationReadout.HasExactThreeBodyCorrelationData
    (readout : ReducedThreeBodyCorrelationReadout) : Prop :=
  readout.exactThreeBodyCorrelationResidualValue = 0

noncomputable def controlledPairDataWithoutExactThreeBodyIdentity :
    ReducedThreeBodyCorrelationReadout where
  shortDistanceIdentityResidualValue := 0
  longDistanceIdentityResidualValue := 0
  intermediateIdentityResidualValue := 1
  measuredPairCorrelationResidualValue := 0
  exactThreeBodyCorrelationResidualValue := 1

theorem kirkwood_limits_do_not_supply_rigorous_identity_proof :
    controlledPairDataWithoutExactThreeBodyIdentity.HasCorrectKirkwoodLimits ∧
      ¬controlledPairDataWithoutExactThreeBodyIdentity.HasRigorousThreeBodyIdentity := by
  norm_num [
    ReducedThreeBodyCorrelationReadout.HasCorrectKirkwoodLimits,
    ReducedThreeBodyCorrelationReadout.HasRigorousThreeBodyIdentity,
    controlledPairDataWithoutExactThreeBodyIdentity]

theorem pair_diffraction_data_do_not_supply_exact_three_body_data :
    controlledPairDataWithoutExactThreeBodyIdentity.HasMeasuredPairDiffractionData ∧
      ¬controlledPairDataWithoutExactThreeBodyIdentity.HasExactThreeBodyCorrelationData := by
  norm_num [
    ReducedThreeBodyCorrelationReadout.HasMeasuredPairDiffractionData,
    ReducedThreeBodyCorrelationReadout.HasExactThreeBodyCorrelationData,
    controlledPairDataWithoutExactThreeBodyIdentity]

structure ReducedBackflowInterpretationReadout where
  currentConservationResidualValue : Real
  vortexInterpretationResidualValue : Real
  vortexOntologyResidualValue : Real
  linearizedHighMomentumResidualValue : Real
  nonlinearHighMomentumResidualValue : Real

def ReducedBackflowInterpretationReadout.HasCurrentConservingBackflow
    (readout : ReducedBackflowInterpretationReadout) : Prop :=
  readout.currentConservationResidualValue = 0

def ReducedBackflowInterpretationReadout.HasVortexInterpretation
    (readout : ReducedBackflowInterpretationReadout) : Prop :=
  readout.vortexInterpretationResidualValue = 0

def ReducedBackflowInterpretationReadout.HasExactVortexOntology
    (readout : ReducedBackflowInterpretationReadout) : Prop :=
  readout.vortexOntologyResidualValue = 0

def ReducedBackflowInterpretationReadout.HasLinearizedHighMomentumCalculation
    (readout : ReducedBackflowInterpretationReadout) : Prop :=
  readout.linearizedHighMomentumResidualValue = 0

def ReducedBackflowInterpretationReadout.HasNonlinearHighMomentumCalculation
    (readout : ReducedBackflowInterpretationReadout) : Prop :=
  readout.nonlinearHighMomentumResidualValue = 0

noncomputable def conservedBackflowWithOpenVortexAndNonlinearClaims :
    ReducedBackflowInterpretationReadout where
  currentConservationResidualValue := 0
  vortexInterpretationResidualValue := 0
  vortexOntologyResidualValue := 1
  linearizedHighMomentumResidualValue := 0
  nonlinearHighMomentumResidualValue := 1

theorem current_conserving_backflow_does_not_supply_vortex_ontology :
    conservedBackflowWithOpenVortexAndNonlinearClaims.HasCurrentConservingBackflow ∧
      ¬conservedBackflowWithOpenVortexAndNonlinearClaims.HasExactVortexOntology := by
  norm_num [
    ReducedBackflowInterpretationReadout.HasCurrentConservingBackflow,
    ReducedBackflowInterpretationReadout.HasExactVortexOntology,
    conservedBackflowWithOpenVortexAndNonlinearClaims]

theorem vortex_interpretation_does_not_supply_exact_ontology :
    conservedBackflowWithOpenVortexAndNonlinearClaims.HasVortexInterpretation ∧
      ¬conservedBackflowWithOpenVortexAndNonlinearClaims.HasExactVortexOntology := by
  norm_num [
    ReducedBackflowInterpretationReadout.HasVortexInterpretation,
    ReducedBackflowInterpretationReadout.HasExactVortexOntology,
    conservedBackflowWithOpenVortexAndNonlinearClaims]

theorem linearized_high_momentum_limit_does_not_supply_nonlinear_calculation :
    conservedBackflowWithOpenVortexAndNonlinearClaims.HasLinearizedHighMomentumCalculation ∧
      ¬conservedBackflowWithOpenVortexAndNonlinearClaims.HasNonlinearHighMomentumCalculation := by
  norm_num [
    ReducedBackflowInterpretationReadout.HasLinearizedHighMomentumCalculation,
    ReducedBackflowInterpretationReadout.HasNonlinearHighMomentumCalculation,
    conservedBackflowWithOpenVortexAndNonlinearClaims]

theorem calculated_high_branch_does_not_make_it_lowest :
    controlledRotonEstimateWithoutExactSpectrum.HasCalculatedHighMomentumBranch ∧
      ¬controlledRotonEstimateWithoutExactSpectrum.HasLowestHighMomentumBranch := by
  norm_num [
    ReducedExcitationEnergyReadout.HasCalculatedHighMomentumBranch,
    ReducedExcitationEnergyReadout.HasLowestHighMomentumBranch,
    controlledRotonEstimateWithoutExactSpectrum]

theorem good_gap_energy_does_not_guarantee_all_observables :
    controlledRotonEstimateWithoutExactSpectrum.HasReportedRotonGapInterval ∧
      ¬controlledRotonEstimateWithoutExactSpectrum.HasAccurateAllObservables := by
  norm_num [
    ReducedExcitationEnergyReadout.HasReportedRotonGapInterval,
    ReducedExcitationEnergyReadout.HasAccurateAllObservables,
    controlledRotonEstimateWithoutExactSpectrum]

theorem reasonable_wave_function_judgment_does_not_supply_exact_energy :
    controlledRotonEstimateWithoutExactSpectrum.HasPhysicallyReasonableTrialState ∧
      ¬controlledRotonEstimateWithoutExactSpectrum.HasExactRotonEnergy := by
  norm_num [
    ReducedExcitationEnergyReadout.HasPhysicallyReasonableTrialState,
    ReducedExcitationEnergyReadout.HasExactRotonEnergy,
    controlledRotonEstimateWithoutExactSpectrum]

theorem finite_error_interval_does_not_supply_single_mode_saturation :
    controlledRotonEstimateWithoutExactSpectrum.HasReportedRotonGapInterval ∧
      ¬controlledRotonEstimateWithoutExactSpectrum.HasSingleModeSaturation := by
  norm_num [
    ReducedExcitationEnergyReadout.HasReportedRotonGapInterval,
    ReducedExcitationEnergyReadout.HasSingleModeSaturation,
    controlledRotonEstimateWithoutExactSpectrum]

end Countermodels

theorem complete_result_retains_upper_bound_and_error_interval
    (framework : CorrelatedExcitationFramework T)
    (complete : framework.CompleteScopedResult) :
    framework.improvedTrialEnergyUpperBoundsLowestExcitationAt
        framework.trialEnergy framework.lowestSectorEnergy
          framework.selectedMomentum framework.helium framework.rotonRegime ∧
    framework.improvedGapEstimatedBetweenTenPointNineAndTwelvePointOneAt
        framework.improvedRotonGap framework.helium framework.rotonRegime := by
  rcases complete with ⟨_, _, _, _, _, _, _, _, spectrum, _, _, accuracy, _⟩
  rcases accuracy with ⟨_, _, _, _, _, _, interval, _, _⟩
  exact ⟨spectrum.2.2.2.2.1, interval⟩

theorem complete_result_retains_nonexact_and_high_momentum_scope
    (framework : CorrelatedExcitationFramework T)
    (complete : framework.CompleteScopedResult)
    (notExact : ¬framework.improvedTrialEnergyEqualsExactSectorMinimumAt
      framework.trialEnergy framework.lowestSectorEnergy
        framework.selectedMomentum framework.helium framework.rotonRegime) :
    ¬framework.improvedTrialEnergyEqualsExactSectorMinimumAt
        framework.trialEnergy framework.lowestSectorEnergy
          framework.selectedMomentum framework.helium framework.rotonRegime ∧
      ¬framework.highMomentumComputedBranchAcceptedAsLowestSpectrumAt
        framework.trialEnergy framework.helium framework.highMomentumRegime := by
  rcases complete with ⟨_, _, _, _, _, _, _, _, _, _, regime, _, _⟩
  rcases regime with ⟨_, _, _, _, notLowest, _, _, _⟩
  exact ⟨notExact, notLowest⟩

end CorrelatedExcitationFramework

end PhysicsLogic.Papers.FeynmanCohen1956
