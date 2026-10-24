import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import PhysicsLogic.Framework.ControlledSymmetryFalsification
import PhysicsLogic.Paradigm.Causality
import PhysicsLogic.Paradigm.ExperimentalInference
import PhysicsLogic.Paradigm.ExperimentalSymmetryInference
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.UncertaintyAssessment
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.Symmetry
import PhysicsLogic.Philosophy.TheoryModel

/-!
# Formal Logic of Garwin, Lederman, and Weinrich 1957

This module parses the argument of R. L. Garwin, L. M. Lederman, and
M. Weinrich, *Observations of the Failure of Conservation of Parity and
Charge Conjugation in Meson Decays: the Magnetic Moment of the Free Muon*.

The paper's beam preparation, delayed coincidence, spin-precession scan,
stopped-pion control, parity inference, conditional charge-conjugation
inference, angular fit, magnetic-moment estimates, detector-rotation check,
model comparison, and material extensions are represented by separate
proposition-valued routes. Experimental calculations and physical
interpretations remain explicit theorem parameters. Finite-accuracy estimates,
strong-probability assessments, approximate model agreement, and proposed
future experiments are not promoted to exact or established conclusions.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.GarwinLedermanWeinrich1957

open PhysicsLogic.Paradigm.Causality
open PhysicsLogic.Paradigm.ExperimentalInference
open PhysicsLogic.Paradigm.ExperimentalSymmetryInference
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.UncertaintyAssessment
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Philosophy.Symmetry
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Framework

universe u

inductive GLWTheory where
  | weakMesonDecay
deriving DecidableEq, Repr

inductive GLWModel where
  | stoppedMuonPrecessionExperiment
deriving DecidableEq, Repr

inductive GLWWorld where
  | selectedPionMuonDecayChain
deriving DecidableEq, Repr

/-- The paper-local stopped-muon precession parity derivation. -/
inductive GLWParityFalsificationDerivation where
  | stoppedMuonPrecessionAsymmetry

inductive GLWHypothesis where
  | parityConserving
  | parityViolating
  | twoComponentNeutrino
deriving DecidableEq, Repr

inductive GLWOutcome where
  | reflectionSymmetricDistribution
  | currentDependentAsymmetry
  | highEnergyRatio
deriving DecidableEq, Repr

inductive GLWPrecessionOutcome where
  | zeroFieldPattern
  | precessedPattern
deriving DecidableEq, Repr

inductive GLWExperimentalControl where
  | stoppedPionControl
deriving DecidableEq, Repr

inductive GLWControlResult where
  | noCurrentDependence
deriving DecidableEq, Repr

/-- The dominant uncertainty source explicitly identified in the original paper. -/
inductive MuonMomentUncertaintySource where
  | carbonTargetMagneticField
deriving DecidableEq, Repr

inductive GLWArtifactAlternative where
  | fieldInducedCountingChange
deriving DecidableEq, Repr

inductive GLWStatusClaim where
  | parityViolation
  | chargeConjugationViolation
  | timeReversalViolation
  | exactGTwo
  | spinOneHalf
  | uniqueTwoComponentModel
  | precisionExperimentCompleted
deriving DecidableEq, Repr

inductive GLWClaim where
  | decayProposal
  | apparatusReady
  | polarizedAsymmetry
  | selectedArtifactExcluded
  | performedCausalInfluence
  | parityViolated
  | chargeConjugationViolated
  | angularFitScoped
  | finiteAccuracyMoment
  | qualifiedSpinAssessment
  | approximateModelComparison
  | materialExtensions
  | prospectivePrecision
deriving DecidableEq, Repr

structure Garwin1957Types where
  Description : Type u
  Experiment : Type u
  Beam : Type u
  BeamState : Type u
  Target : Type u
  Preparation : Type u
  Intervention : Type u
  Procedure : Type u
  Apparatus : Type u
  Quantity : Type u
  Value : Type u
  Record : Type u
  Decay : Type u
  Particle : Type u
  Law : Type u
  Transformation : Type u
  AngularConfiguration : Type u
  Distribution : Type u
  CountRate : Type u
  Direction : Type u
  Spin : Type u
  Field : Type u
  Current : Type u
  Gate : Type u
  Coincidence : Type u
  EnergyThreshold : Type u
  Coefficient : Type u
  MagneticMoment : Type u
  Ratio : Type u
  Angle : Type u
  Correction : Type u
  Material : Type u
  Regime : Type u

/--
Typed readout of the two angular formulas printed on journal p. 1416. The
observed distribution and fitted curve stay distinct because detector and
gate smearing are separate later inputs.
-/
structure AngularDistributionFormulaReadout
    (Distribution Coefficient AngularConfiguration : Type u) where
  selectedObservedDistribution : Distribution
  selectedFittedDistribution : Distribution
  selectedCoefficient : Coefficient
  selectedTheoreticalCoefficient : Coefficient
  coefficientValueAt : Coefficient -> Real
  angleRadianValueAt : AngularConfiguration -> Real
  normalizedCountRateValueAt :
    Distribution -> AngularConfiguration -> Real
  rawTheoreticalCurveValueAt : Distribution -> Real -> Real

namespace AngularDistributionFormulaReadout

variable {Distribution Coefficient AngularConfiguration : Type u}

/--
Physical Review p. 1416: the positron analyzer distribution has the printed
form `1 + a cos(theta)` before the current scan carries it past the
fixed detector.
-/
def OnePlusACosThetaAt
    (readout :
      AngularDistributionFormulaReadout
        Distribution Coefficient AngularConfiguration) : Prop :=
  ∀ configuration : AngularConfiguration,
    readout.normalizedCountRateValueAt
        readout.selectedObservedDistribution configuration =
      1 + readout.coefficientValueAt readout.selectedCoefficient *
        Real.cos (readout.angleRadianValueAt configuration)

/--
Physical Review p. 1416 and Fig. 2: the unsmeared theoretical curve used
before the detector, gate-width, decay, and residual-field corrections is
`1 - (1 / 3) cos(theta)`.
-/
def OneMinusThirdCosThetaAt
    (readout :
      AngularDistributionFormulaReadout
        Distribution Coefficient AngularConfiguration) : Prop :=
  readout.coefficientValueAt readout.selectedTheoreticalCoefficient =
      (-1 / 3 : Real) ∧
    ∀ theta : Real,
      readout.rawTheoreticalCurveValueAt
          readout.selectedFittedDistribution theta =
        1 - (1 / 3 : Real) * Real.cos theta

def SourceFormulaAt
    (readout :
      AngularDistributionFormulaReadout
        Distribution Coefficient AngularConfiguration) : Prop :=
  readout.OnePlusACosThetaAt ∧
    readout.OneMinusThirdCosThetaAt

/-- The source package retains both printed angular forms. -/
theorem source_formula_retains_observed_and_theoretical_angular_forms
    (readout :
      AngularDistributionFormulaReadout
        Distribution Coefficient AngularConfiguration)
    (formula : readout.SourceFormulaAt) :
    readout.OnePlusACosThetaAt ∧
      readout.OneMinusThirdCosThetaAt :=
  formula

/-- At zero angle the printed `1 - (1 / 3) cos(theta)` curve is `2 / 3`. -/
theorem one_minus_third_curve_at_zero_is_two_thirds
    (readout :
      AngularDistributionFormulaReadout
        Distribution Coefficient AngularConfiguration)
    (formula : readout.OneMinusThirdCosThetaAt) :
    readout.rawTheoreticalCurveValueAt
        readout.selectedFittedDistribution 0 = (2 / 3 : Real) := by
  rw [formula.2 0]
  norm_num

end AngularDistributionFormulaReadout

/-!
The framework stores only selected physical data and relation families.
No field supplies a proof of a proposal, calculation, symmetry conclusion,
parameter estimate, or desired final result.
-/
structure GarwinExperimentFramework (T : Garwin1957Types) where
  selectedDescription : T.Description
  selectedExperiment : T.Experiment
  positivePionBeam : T.Beam
  forwardPositiveMuonBeam : T.Beam
  stoppedPionMuonBeam : T.Beam
  negativeMuonBeam : T.Beam
  transportedPolarizedState : T.BeamState
  isotropicControlState : T.BeamState
  carbonTarget : T.Target
  polyethyleneTarget : T.Target
  calciumTarget : T.Target
  emulsionTarget : T.Target
  forwardDecayPreparation : T.Preparation
  stoppedPionControlPreparation : T.Preparation
  fieldScanIntervention : T.Intervention
  detectorRotationIntervention : T.Intervention
  delayedElectronProcedure : T.Procedure
  precessionScanProcedure : T.Procedure
  selectedApparatus : T.Apparatus
  asymmetryQuantity : T.Quantity
  magneticMomentQuantity : T.Quantity
  largeAsymmetryValue : T.Value
  nullControlValue : T.Value
  precessionScanRecord : T.Record
  stoppedPionControlRecord : T.Record
  rotatedCounterRecord : T.Record
  highEnergyRecord : T.Record
  negativeMuonRecord : T.Record
  materialComparisonRecord : T.Record
  positivePionDecay : T.Decay
  positiveMuonDecay : T.Decay
  negativeMuonDecay : T.Decay
  positivePion : T.Particle
  positiveMuon : T.Particle
  negativeMuon : T.Particle
  positron : T.Particle
  selectedWeakDecayLaw : T.Law
  spaceReflection : T.Transformation
  forwardConfiguration : T.AngularConfiguration
  reflectedConfiguration : T.AngularConfiguration
  zeroFieldConfiguration : T.AngularConfiguration
  rotatedDetectorConfiguration : T.AngularConfiguration
  selectedAngularDistribution : T.Distribution
  fittedAngularDistribution : T.Distribution
  forwardCountRate : T.CountRate
  reflectedCountRate : T.CountRate
  forwardDirection : T.Direction
  backwardDirection : T.Direction
  selectedMuonSpin : T.Spin
  spinOneHalf : T.Spin
  zeroVerticalField : T.Field
  verticalPrecessionField : T.Field
  residualCyclotronField : T.Field
  selectedMagnetizingCurrent : T.Current
  delayedGate : T.Gate
  stopCoincidence : T.Coincidence
  electronEnergyThreshold : T.EnergyThreshold
  highEnergyElectronThreshold : T.EnergyThreshold
  asymmetryCoefficient : T.Coefficient
  completePolarizationCoefficient : T.Coefficient
  positiveMuonMoment : T.MagneticMoment
  negativeMuonMoment : T.MagneticMoment
  predictedHighEnergyRatio : T.Ratio
  observedHighEnergyRatio : T.Ratio
  detectorRotationAngle : T.Angle
  precessionShiftAngle : T.Angle
  gateWidthCorrection : T.Correction
  experimentalRegime : T.Regime
  highEnergyRegime : T.Regime
  negativeMuonRegime : T.Regime
  materialComparisonRegime : T.Regime
  angularDistributionFormulaReadout :
    AngularDistributionFormulaReadout
      T.Distribution T.Coefficient T.AngularConfiguration

  validity : ValidityContext T.Description T.Regime
  preparesAt :
    T.Preparation -> T.Beam -> T.BeamState -> T.Regime -> Prop
  performsAt :
    T.Procedure -> T.Apparatus -> T.Intervention -> T.Beam ->
      T.BeamState -> T.BeamState -> T.Record -> T.Regime -> Prop
  recordIndicatesAt : T.Record -> T.Quantity -> T.Value -> T.Regime -> Prop

  lawInvariantUnder : T.Law -> T.Transformation -> Prop
  configurationTransformsTo :
    T.Transformation -> T.AngularConfiguration ->
      T.AngularConfiguration -> Prop
  angularCountRate : T.Distribution -> T.AngularConfiguration -> T.CountRate
  configurationAdmissibleAt : T.AngularConfiguration -> T.Regime -> Prop
  physicalTransformation : T.Transformation -> Prop

  leeYangWeakSymmetryProposalAdvancedAt : T.Regime -> Prop
  leeYangProposalIncludesPossibleViolationAt :
    GLWStatusClaim -> T.Regime -> Prop
  successiveDecayChainSelectedAt : T.Decay -> T.Decay -> T.Regime -> Prop
  pionDecayProducesMuonAndNeutrinoAt :
    T.Decay -> T.Particle -> T.Particle -> T.Regime -> Prop
  muonDecayProducesPositronAndNeutrinosAt :
    T.Decay -> T.Particle -> T.Particle -> T.Regime -> Prop
  parityFailurePredictsLongitudinalMuonPolarizationAt :
    T.Decay -> T.Beam -> T.Direction -> T.Regime -> Prop
  positronDistributionAnalyzesMuonPolarizationAt :
    T.Decay -> T.Distribution -> T.Spin -> T.Regime -> Prop
  longitudinalPolarizationEnablesMomentMeasurementAt :
    T.Beam -> T.MagneticMoment -> T.Regime -> Prop

  beamFormedByForwardPionDecayInFlightAt :
    T.Beam -> T.Beam -> T.Decay -> T.Regime -> Prop
  beamStoppedInTargetAt : T.Beam -> T.Target -> T.Regime -> Prop
  stopTaggedByCoincidenceAt :
    T.Beam -> T.Coincidence -> T.Regime -> Prop
  delayedGateSelectsAfterStopAt :
    T.Gate -> T.Coincidence -> T.Regime -> Prop
  gateWindowMicrosecondsAt : T.Gate -> Real -> Real -> T.Regime -> Prop
  detectorThresholdSelectsElectronsAt :
    T.EnergyThreshold -> T.Apparatus -> T.Regime -> Prop
  thresholdMeVAt : T.EnergyThreshold -> Real -> T.Regime -> Prop
  gatedElectronRecordObtainedAt :
    T.Record -> T.Beam -> T.Target -> T.Gate -> T.EnergyThreshold ->
      T.Regime -> Prop

  gNearTwoMaintainsPolarizationDuringTransportAt :
    T.Beam -> T.Regime -> Prop
  slowingStoppingAndWaitingPreservePolarizationAt :
    T.Beam -> T.Target -> T.Regime -> Prop
  angularDistributionHasOnePlusACosThetaFormAt :
    T.Distribution -> T.Coefficient -> T.Regime -> Prop
  zeroFieldSamplesSelectedAngleAt :
    T.Field -> T.AngularConfiguration -> T.Regime -> Prop
  verticalFieldPrecessesSpinAt :
    T.Field -> T.Spin -> T.Regime -> Prop
  magnetizingCurrentControlsFieldAt :
    T.Current -> T.Field -> T.Regime -> Prop
  precessionCarriesDistributionWithSpinAt :
    T.Distribution -> T.Spin -> T.Field -> T.Regime -> Prop
  currentScanSamplesAngularDistributionAt :
    T.Procedure -> T.Distribution -> T.Current -> T.Regime -> Prop
  currentDependentAsymmetryObservedAt :
    T.Record -> T.CountRate -> T.CountRate -> T.Regime -> Prop
  observedAsymmetryEstablishesStrongPolarizationAt :
    T.Record -> T.Beam -> T.Regime -> Prop

  absorberReductionStopsPionsAtTargetAt : T.Target -> T.Regime -> Prop
  controlElectronRateIncreasesTenfoldAt : T.Record -> T.Regime -> Prop
  controlMuonsEmittedIsotropicallyAt : T.Beam -> T.Regime -> Prop
  controlCurrentRatioApproximatelyAt : T.Record -> Real -> T.Regime -> Prop
  controlCurrentRatioUncertaintyAt : T.Record -> Real -> T.Regime -> Prop
  noCurrentDependenceObservedAt : T.Record -> T.Regime -> Prop
  magnetizingCurrentOnlySelectedEffectIsSpinPrecessionAt :
    T.Current -> T.Regime -> Prop
  selectedFieldCountingAlternativeConsideredAt : T.Regime -> Prop
  stoppedPionControlExcludesSelectedFieldAlternativeAt :
    T.Record -> T.Regime -> Prop
  everyCountingArtifactExcludedAt : T.Regime -> Prop

  parityMapsSelectedConfigurationsAt :
    T.Transformation -> T.AngularConfiguration -> T.AngularConfiguration ->
      T.Regime -> Prop
  selectedDecayParityViolatedAt : T.Decay -> T.Regime -> Prop
  chargeConjugationViolatedAt : T.Decay -> T.Regime -> Prop
  timeReversalViolationEstablishedAt : T.Decay -> T.Regime -> Prop

  theoreticalCurveUsesOneMinusThirdCosAt :
    T.Distribution -> T.Regime -> Prop
  fittedCurveUsesGTwoAt : T.Distribution -> T.Regime -> Prop
  detectorBreadthFoldedIntoFitAt : T.Distribution -> T.Regime -> Prop
  gateSmearingAndDecayFoldedIntoFitAt : T.Distribution -> T.Regime -> Prop
  residualFieldFoldedIntoFitAt :
    T.Distribution -> T.Field -> T.Regime -> Prop
  curveFitsPrecessionRecordAt : T.Distribution -> T.Record -> T.Regime -> Prop
  decayTimePolarizationFractionKnownAt : T.Beam -> T.Regime -> Prop
  coefficientLowerBoundEstablishedAt :
    T.Coefficient -> T.Record -> T.Regime -> Prop
  coefficientApproximatelyAt : T.Coefficient -> Real -> T.Regime -> Prop
  coefficientUncertaintyAt : T.Coefficient -> Real -> T.Regime -> Prop
  completePolarizationAt : T.Beam -> T.Regime -> Prop
  exactCoefficientEstablishedAt : T.Coefficient -> T.Regime -> Prop

  peakValleyFieldIntervalObservedAt : T.Record -> T.Regime -> Prop
  finiteGateMomentCorrectionAppliedAt :
    T.Correction -> T.Record -> T.Regime -> Prop
  correctionApproximatelyAt : T.Correction -> Real -> T.Regime -> Prop
  magneticMomentExtractedFromFieldIntervalAt :
    T.MagneticMoment -> T.Record -> T.Correction -> T.Regime -> Prop
  gValueApproximatelyAt : T.MagneticMoment -> Real -> T.Regime -> Prop
  gUncertaintyAt : T.MagneticMoment -> Real -> T.Regime -> Prop
  fieldIntervalRelativeUncertaintyAt :
    T.MagneticMoment -> Real -> T.Regime -> Prop
  momentUncertaintyDominatedByCarbonFieldAt :
    T.MagneticMoment -> T.Target -> T.Regime -> Prop
  beamDeflectionEquatesSpinAndCyclotronFrequenciesAt :
    T.Beam -> T.Regime -> Prop
  independentGTwoEvidenceAt : T.Beam -> T.Regime -> Prop
  independentGRelativeAccuracyAt : T.Beam -> Real -> T.Regime -> Prop
  exactGTwoEstablishedAt : T.MagneticMoment -> T.Regime -> Prop
  precisionMagneticResonanceExperimentProposedAt : T.Regime -> Prop
  precisionMagneticResonanceExperimentPerformedAt : T.Regime -> Prop

  detectorShiftedByAngleAt :
    T.AngularConfiguration -> T.Angle -> T.Regime -> Prop
  precessionCurveShiftObservedAt : T.Record -> T.Angle -> T.Regime -> Prop
  angleApproximatelyDegreesAt : T.Angle -> Real -> T.Regime -> Prop
  shiftMatchesDetectorRotationAt : T.Angle -> T.Angle -> T.Regime -> Prop
  distributionHasTwoPiSymmetryAt : T.Distribution -> T.Regime -> Prop
  momentSignEstablishedAt : T.MagneticMoment -> T.Regime -> Prop
  spinOneHalfVeryStronglyProbableAt : T.Particle -> T.Regime -> Prop
  spinOneHalfEstablishedAt : T.Particle -> T.Regime -> Prop

  twoComponentNeutrinoModelProposedAt : T.Regime -> Prop
  highEnergyThresholdSelectedAt : T.EnergyThreshold -> T.Regime -> Prop
  modelPredictsRatioAt : T.Ratio -> T.Regime -> Prop
  ratioObservedAt : T.Record -> T.Ratio -> T.Regime -> Prop
  ratioApproximatelyAt : T.Ratio -> Real -> T.Regime -> Prop
  ratioUncertaintyAt : T.Ratio -> Real -> T.Regime -> Prop
  ratiosAgreeApproximatelyAt : T.Ratio -> T.Ratio -> T.Regime -> Prop
  proofNoteEnergyDependenceObservedAt : T.Record -> T.Regime -> Prop
  proofNoteEnergyDependenceValuesAt :
    T.Record -> Real -> Real -> Real -> Real -> Real -> Real -> T.Regime -> Prop
  proofNoteRoughlyAgreesWithModelAt : T.Record -> T.Regime -> Prop
  exactModelAgreementEstablishedAt : T.Regime -> Prop
  modelUniquelyConfirmedAt : T.Regime -> Prop

  negativeMuonAsymmetryObservedAt : T.Record -> T.Regime -> Prop
  negativeMuonAsymmetryCoefficientApproximatelyAt :
    T.Record -> Real -> T.Regime -> Prop
  negativeMuonAsymmetryMuchSmallerAt : T.Record -> T.Regime -> Prop
  negativeMuonAsymmetryPeaksBackwardAt : T.Record -> T.Regime -> Prop
  negativeMomentEstablishedAt : T.MagneticMoment -> T.Regime -> Prop
  negativeMomentMagnitudeRoughlyAgreesAt :
    T.MagneticMoment -> T.MagneticMoment -> T.Regime -> Prop
  materialHasLargeAsymmetryAt : T.Target -> T.Regime -> Prop
  emulsionAsymmetryAboutHalfCarbonAt :
    T.Target -> T.Target -> T.Regime -> Prop
  emulsionPeakValleyRatioAt : T.Record -> Real -> Real -> T.Regime -> Prop
  targetIndependentAsymmetryAt : T.Regime -> Prop
  polarizedMuonsProposedAsMaterialProbeAt : T.Regime -> Prop

  proposalAdjustedAfterEvidence : GLWHypothesis -> T.Regime -> Prop
  outcomePredictedBeforeEvidence : GLWHypothesis -> GLWOutcome -> T.Regime -> Prop
  modelOfTheory : GLWModel -> GLWTheory -> Prop
  modelRepresentsWorld : GLWModel -> GLWWorld -> T.Regime -> Prop
  modelClaim : GLWModel -> GLWClaim -> T.Regime -> Prop
  theoryClaim : GLWTheory -> GLWClaim -> T.Regime -> Prop
  physicalClaim : GLWWorld -> GLWClaim -> T.Regime -> Prop

namespace GarwinExperimentFramework

variable {T : Garwin1957Types}

/-- Distinct physical count rates are unequal values, not an independent
proposition-valued tag. The selected-regime argument preserves the paper API. -/
def countRatesDistinctAt (_framework : GarwinExperimentFramework T)
    (first second : T.CountRate) (_regime : T.Regime) : Prop := first ≠ second

def toValidityContext (framework : GarwinExperimentFramework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

def toSymmetryContext (framework : GarwinExperimentFramework T) :
    PhysicalSymmetryContext
      T.Transformation T.Law T.AngularConfiguration T.Distribution
        T.CountRate T.Regime where
  lawInvariantUnder := framework.lawInvariantUnder
  stateTransformsTo := framework.configurationTransformsTo
  observableValue := framework.angularCountRate
  physicallyAdmissible := framework.configurationAdmissibleAt
  physicalTransformation := framework.physicalTransformation

/-! ## Proposal and selected decay chain -/

def DecayProposalSetup (framework : GarwinExperimentFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.experimentalRegime ∧
    framework.leeYangWeakSymmetryProposalAdvancedAt
      framework.experimentalRegime ∧
    framework.leeYangProposalIncludesPossibleViolationAt
      .parityViolation framework.experimentalRegime ∧
    framework.leeYangProposalIncludesPossibleViolationAt
      .chargeConjugationViolation framework.experimentalRegime ∧
    framework.leeYangProposalIncludesPossibleViolationAt
      .timeReversalViolation framework.experimentalRegime ∧
    framework.successiveDecayChainSelectedAt
      framework.positivePionDecay framework.positiveMuonDecay
        framework.experimentalRegime ∧
    framework.pionDecayProducesMuonAndNeutrinoAt
      framework.positivePionDecay framework.positivePion
        framework.positiveMuon framework.experimentalRegime ∧
    framework.muonDecayProducesPositronAndNeutrinosAt
      framework.positiveMuonDecay framework.positiveMuon framework.positron
        framework.experimentalRegime

def DecayProposalCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.DecayProposalSetup ->
    framework.parityFailurePredictsLongitudinalMuonPolarizationAt
        framework.positivePionDecay framework.forwardPositiveMuonBeam
          framework.forwardDirection framework.experimentalRegime ∧
      framework.positronDistributionAnalyzesMuonPolarizationAt
        framework.positiveMuonDecay framework.selectedAngularDistribution
          framework.selectedMuonSpin framework.experimentalRegime ∧
      framework.longitudinalPolarizationEnablesMomentMeasurementAt
        framework.forwardPositiveMuonBeam framework.positiveMuonMoment
          framework.experimentalRegime

def DecayProposalResult (framework : GarwinExperimentFramework T) : Prop :=
  framework.DecayProposalSetup ∧
    framework.parityFailurePredictsLongitudinalMuonPolarizationAt
        framework.positivePionDecay framework.forwardPositiveMuonBeam
          framework.forwardDirection framework.experimentalRegime ∧
      framework.positronDistributionAnalyzesMuonPolarizationAt
        framework.positiveMuonDecay framework.selectedAngularDistribution
          framework.selectedMuonSpin framework.experimentalRegime ∧
      framework.longitudinalPolarizationEnablesMomentMeasurementAt
        framework.forwardPositiveMuonBeam framework.positiveMuonMoment
          framework.experimentalRegime

theorem lee_yang_proposal_selects_pion_muon_polarization_test
    (framework : GarwinExperimentFramework T)
    (setup : framework.DecayProposalSetup)
    (calculation : framework.DecayProposalCalculation) :
    framework.DecayProposalResult := by
  exact ⟨setup, calculation setup⟩

/-! ## Stopped-muon apparatus and delayed electron record -/

def StoppedMuonApparatusSetup
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.experimentalRegime ∧
    framework.preparesAt
      framework.forwardDecayPreparation framework.forwardPositiveMuonBeam
        framework.transportedPolarizedState framework.experimentalRegime ∧
    framework.beamFormedByForwardPionDecayInFlightAt
      framework.forwardPositiveMuonBeam framework.positivePionBeam
        framework.positivePionDecay framework.experimentalRegime ∧
    framework.beamStoppedInTargetAt
      framework.forwardPositiveMuonBeam framework.carbonTarget
        framework.experimentalRegime ∧
    framework.stopTaggedByCoincidenceAt
      framework.forwardPositiveMuonBeam framework.stopCoincidence
        framework.experimentalRegime ∧
    framework.delayedGateSelectsAfterStopAt
      framework.delayedGate framework.stopCoincidence
        framework.experimentalRegime ∧
    framework.gateWindowMicrosecondsAt
      framework.delayedGate 0.75 2.0 framework.experimentalRegime ∧
    framework.detectorThresholdSelectsElectronsAt
      framework.electronEnergyThreshold framework.selectedApparatus
        framework.experimentalRegime ∧
    framework.thresholdMeVAt
      framework.electronEnergyThreshold 25
        framework.experimentalRegime

def DelayedDetectionCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusSetup ->
    framework.gatedElectronRecordObtainedAt
        framework.precessionScanRecord framework.forwardPositiveMuonBeam
          framework.carbonTarget framework.delayedGate
            framework.electronEnergyThreshold framework.experimentalRegime ∧
      framework.performsAt
        framework.delayedElectronProcedure framework.selectedApparatus
          framework.fieldScanIntervention framework.forwardPositiveMuonBeam
            framework.transportedPolarizedState
              framework.transportedPolarizedState
                framework.precessionScanRecord framework.experimentalRegime

def StoppedMuonApparatusResult
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusSetup ∧
    framework.gatedElectronRecordObtainedAt
        framework.precessionScanRecord framework.forwardPositiveMuonBeam
          framework.carbonTarget framework.delayedGate
            framework.electronEnergyThreshold framework.experimentalRegime ∧
      framework.performsAt
        framework.delayedElectronProcedure framework.selectedApparatus
          framework.fieldScanIntervention framework.forwardPositiveMuonBeam
            framework.transportedPolarizedState
              framework.transportedPolarizedState
                framework.precessionScanRecord framework.experimentalRegime

theorem stopped_muon_coincidence_and_delayed_gate_establish_selected_record
    (framework : GarwinExperimentFramework T)
    (setup : framework.StoppedMuonApparatusSetup)
    (calculation : framework.DelayedDetectionCalculation) :
    framework.StoppedMuonApparatusResult := by
  exact ⟨setup, calculation setup⟩

/-! ## Spin-precession scan and polarization interpretation -/

/--
The selected precession route keeps the literal `1 + a cos(theta)` analyzer
formula for the selected distribution and asymmetry coefficient.
-/
def SelectedObservedAngularFormulaAt
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.angularDistributionFormulaReadout.selectedObservedDistribution =
      framework.selectedAngularDistribution ∧
    framework.angularDistributionFormulaReadout.selectedCoefficient =
      framework.asymmetryCoefficient ∧
      framework.angularDistributionFormulaReadout.OnePlusACosThetaAt

def PrecessionScanSetup (framework : GarwinExperimentFramework T) : Prop :=
  framework.gNearTwoMaintainsPolarizationDuringTransportAt
    framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
  framework.slowingStoppingAndWaitingPreservePolarizationAt
    framework.forwardPositiveMuonBeam framework.carbonTarget
      framework.experimentalRegime ∧
  (framework.angularDistributionHasOnePlusACosThetaFormAt
      framework.selectedAngularDistribution framework.asymmetryCoefficient
        framework.experimentalRegime ∧
    framework.SelectedObservedAngularFormulaAt) ∧
  framework.zeroFieldSamplesSelectedAngleAt
    framework.zeroVerticalField framework.zeroFieldConfiguration
      framework.experimentalRegime ∧
  framework.verticalFieldPrecessesSpinAt
    framework.verticalPrecessionField framework.selectedMuonSpin
      framework.experimentalRegime ∧
  framework.magnetizingCurrentControlsFieldAt
    framework.selectedMagnetizingCurrent framework.verticalPrecessionField
      framework.experimentalRegime

/--
The precession setup exposes the actual `1 + a cos(theta)` formula
before the spin-transport and current-scan calculations are applied.
-/
theorem precession_setup_retains_one_plus_a_cos_theta_formula
    (framework : GarwinExperimentFramework T)
    (setup : framework.PrecessionScanSetup) :
    framework.SelectedObservedAngularFormulaAt :=
  setup.2.2.1.2

def PrecessionScanCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusResult ->
    framework.PrecessionScanSetup ->
      framework.precessionCarriesDistributionWithSpinAt
          framework.selectedAngularDistribution framework.selectedMuonSpin
            framework.verticalPrecessionField framework.experimentalRegime ∧
        framework.currentScanSamplesAngularDistributionAt
          framework.precessionScanProcedure framework.selectedAngularDistribution
            framework.selectedMagnetizingCurrent framework.experimentalRegime ∧
        framework.currentDependentAsymmetryObservedAt
          framework.precessionScanRecord framework.forwardCountRate
            framework.reflectedCountRate framework.experimentalRegime ∧
        framework.countRatesDistinctAt
          framework.forwardCountRate framework.reflectedCountRate
            framework.experimentalRegime ∧
        framework.angularCountRate
            framework.selectedAngularDistribution framework.forwardConfiguration ≠
          framework.angularCountRate
            framework.selectedAngularDistribution framework.reflectedConfiguration ∧
        framework.recordIndicatesAt
          framework.precessionScanRecord framework.asymmetryQuantity
            framework.largeAsymmetryValue framework.experimentalRegime


/-- Original pp. 1415-1416: current scan and physical rate calibration are
retained separately from the inequality inferred using the error budget. -/
def BoundedPrecessionScanCalculation
    (framework : GarwinExperimentFramework T) (encode : T.CountRate → Real)
    (budget : RateRecordInference.ErrorBudget) (readout : Real × Real)
    (configuration : RateRecordInference.Configuration) : Prop :=
  framework.StoppedMuonApparatusResult → framework.PrecessionScanSetup →
    framework.precessionCarriesDistributionWithSpinAt
      framework.selectedAngularDistribution framework.selectedMuonSpin
        framework.verticalPrecessionField framework.experimentalRegime ∧
    framework.currentScanSamplesAngularDistributionAt
      framework.precessionScanProcedure framework.selectedAngularDistribution
        framework.selectedMagnetizingCurrent framework.experimentalRegime ∧
    framework.currentDependentAsymmetryObservedAt
      framework.precessionScanRecord framework.forwardCountRate framework.reflectedCountRate
        framework.experimentalRegime ∧
    framework.angularCountRate framework.selectedAngularDistribution framework.forwardConfiguration =
      framework.forwardCountRate ∧
    framework.angularCountRate framework.selectedAngularDistribution framework.reflectedConfiguration =
      framework.reflectedCountRate ∧
    (RateRecordInference.records budget).RecordFiberAt () readout configuration ∧
    configuration.forwardMean = encode framework.forwardCountRate ∧
    configuration.reflectedMean = encode framework.reflectedCountRate ∧
    budget.forward + budget.reflected < |readout.2 - readout.1| ∧
    framework.recordIndicatesAt framework.precessionScanRecord framework.asymmetryQuantity
      framework.largeAsymmetryValue framework.experimentalRegime

theorem bounded_scan_reconstructs_the_precession_calculation
    (framework : GarwinExperimentFramework T) (encode : T.CountRate → Real)
    (budget : RateRecordInference.ErrorBudget) (readout : Real × Real)
    (configuration : RateRecordInference.Configuration)
    (calculation : framework.BoundedPrecessionScanCalculation encode budget readout configuration) :
    framework.PrecessionScanCalculation := by
  intro apparatus setup
  obtain ⟨carried, sampled, observed, forward, reflected, compatible, forwardMean,
    reflectedMean, separated, indicated⟩ := calculation apparatus setup
  have separation := RateRecordInference.a_separated_inhabited_record_excludes_equal_mean_rates
    budget readout ⟨configuration, compatible⟩ separated
  have unequal := RateRecordInference.a_separated_record_distinguishes_the_bound_physical_rates
    encode framework.forwardCountRate framework.reflectedCountRate budget readout configuration
    separation compatible forwardMean reflectedMean
  have angularUnequal : framework.angularCountRate framework.selectedAngularDistribution framework.forwardConfiguration ≠
      framework.angularCountRate framework.selectedAngularDistribution framework.reflectedConfiguration := by
    rw [forward, reflected]
    exact unequal
  exact ⟨carried, sampled, observed, unequal, angularUnequal, indicated⟩


def PolarizationInterpretationCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusResult ->
    framework.PrecessionScanSetup ->
      framework.currentDependentAsymmetryObservedAt
          framework.precessionScanRecord framework.forwardCountRate
            framework.reflectedCountRate framework.experimentalRegime ->
        framework.observedAsymmetryEstablishesStrongPolarizationAt
          framework.precessionScanRecord framework.forwardPositiveMuonBeam
            framework.experimentalRegime

def PrecessionScanResult (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanSetup ∧
    framework.precessionCarriesDistributionWithSpinAt
        framework.selectedAngularDistribution framework.selectedMuonSpin
          framework.verticalPrecessionField framework.experimentalRegime ∧
      framework.currentScanSamplesAngularDistributionAt
        framework.precessionScanProcedure framework.selectedAngularDistribution
          framework.selectedMagnetizingCurrent framework.experimentalRegime ∧
      framework.currentDependentAsymmetryObservedAt
        framework.precessionScanRecord framework.forwardCountRate
          framework.reflectedCountRate framework.experimentalRegime ∧
      framework.countRatesDistinctAt
        framework.forwardCountRate framework.reflectedCountRate
          framework.experimentalRegime ∧
      framework.angularCountRate
          framework.selectedAngularDistribution framework.forwardConfiguration ≠
        framework.angularCountRate
          framework.selectedAngularDistribution framework.reflectedConfiguration ∧
      framework.recordIndicatesAt
        framework.precessionScanRecord framework.asymmetryQuantity
          framework.largeAsymmetryValue framework.experimentalRegime ∧
      framework.observedAsymmetryEstablishesStrongPolarizationAt
        framework.precessionScanRecord framework.forwardPositiveMuonBeam
          framework.experimentalRegime

theorem polarization_preservation_and_precession_scan_establish_strong_muon_polarization
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (setup : framework.PrecessionScanSetup)
    (calculation : framework.PrecessionScanCalculation)
    (interpretation : framework.PolarizationInterpretationCalculation) :
    framework.PrecessionScanResult := by
  rcases calculation apparatus setup with
    ⟨carried, sampled, observed, distinct, angularDistinct, indicated⟩
  exact
    ⟨setup, carried, sampled, observed, distinct, angularDistinct, indicated,
      interpretation apparatus setup observed⟩

/-! ## Stopped-pion control and selected artifact exclusion -/

def StoppedPionControlSetup
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.preparesAt
    framework.stoppedPionControlPreparation framework.stoppedPionMuonBeam
      framework.isotropicControlState framework.experimentalRegime ∧
  framework.absorberReductionStopsPionsAtTargetAt
    framework.carbonTarget framework.experimentalRegime ∧
  framework.beamStoppedInTargetAt
    framework.stoppedPionMuonBeam framework.carbonTarget
      framework.experimentalRegime ∧
  framework.selectedFieldCountingAlternativeConsideredAt
    framework.experimentalRegime

def StoppedPionControlCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusResult ->
    framework.StoppedPionControlSetup ->
      framework.controlElectronRateIncreasesTenfoldAt
          framework.stoppedPionControlRecord framework.experimentalRegime ∧
        framework.controlMuonsEmittedIsotropicallyAt
          framework.stoppedPionMuonBeam framework.experimentalRegime ∧
        framework.controlCurrentRatioApproximatelyAt
          framework.stoppedPionControlRecord 0.989 framework.experimentalRegime ∧
        framework.controlCurrentRatioUncertaintyAt
          framework.stoppedPionControlRecord 0.028 framework.experimentalRegime ∧
        framework.noCurrentDependenceObservedAt
          framework.stoppedPionControlRecord framework.experimentalRegime

def StoppedPionControlInterpretation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusResult ->
    framework.StoppedPionControlSetup ->
      framework.noCurrentDependenceObservedAt
          framework.stoppedPionControlRecord framework.experimentalRegime ->
        framework.magnetizingCurrentOnlySelectedEffectIsSpinPrecessionAt
            framework.selectedMagnetizingCurrent framework.experimentalRegime ∧
          framework.stoppedPionControlExcludesSelectedFieldAlternativeAt
            framework.stoppedPionControlRecord framework.experimentalRegime

def StoppedPionControlScope
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusResult ->
    framework.StoppedPionControlSetup ->
      ¬framework.everyCountingArtifactExcludedAt framework.experimentalRegime

def StoppedPionControlResult
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedPionControlSetup ∧
    framework.controlElectronRateIncreasesTenfoldAt
        framework.stoppedPionControlRecord framework.experimentalRegime ∧
      framework.controlMuonsEmittedIsotropicallyAt
        framework.stoppedPionMuonBeam framework.experimentalRegime ∧
      framework.controlCurrentRatioApproximatelyAt
        framework.stoppedPionControlRecord 0.989 framework.experimentalRegime ∧
      framework.controlCurrentRatioUncertaintyAt
        framework.stoppedPionControlRecord 0.028 framework.experimentalRegime ∧
      framework.noCurrentDependenceObservedAt
        framework.stoppedPionControlRecord framework.experimentalRegime ∧
      framework.magnetizingCurrentOnlySelectedEffectIsSpinPrecessionAt
        framework.selectedMagnetizingCurrent framework.experimentalRegime ∧
      framework.stoppedPionControlExcludesSelectedFieldAlternativeAt
        framework.stoppedPionControlRecord framework.experimentalRegime ∧
      ¬framework.everyCountingArtifactExcludedAt framework.experimentalRegime

theorem stopped_pion_null_scan_excludes_only_the_selected_field_alternative
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (setup : framework.StoppedPionControlSetup)
    (calculation : framework.StoppedPionControlCalculation)
    (interpretation : framework.StoppedPionControlInterpretation)
    (scope : framework.StoppedPionControlScope) :
    framework.StoppedPionControlResult := by
  rcases calculation apparatus setup with
    ⟨rate, isotropic, ratio, ratioUncertainty, nullResult⟩
  rcases interpretation apparatus setup nullResult with
    ⟨onlyEffect, excluded⟩
  exact
    ⟨setup, rate, isotropic, ratio, ratioUncertainty, nullResult, onlyEffect,
      excluded, scope apparatus setup⟩

/-! ## Physical parity falsification -/

def ParityInferenceSetup (framework : GarwinExperimentFramework T) : Prop :=
  framework.physicalTransformation framework.spaceReflection ∧
    framework.configurationTransformsTo
    framework.spaceReflection framework.forwardConfiguration
      framework.reflectedConfiguration ∧
  framework.parityMapsSelectedConfigurationsAt
    framework.spaceReflection framework.forwardConfiguration
      framework.reflectedConfiguration framework.experimentalRegime ∧
  framework.configurationAdmissibleAt
    framework.forwardConfiguration framework.experimentalRegime ∧
  framework.configurationAdmissibleAt
    framework.reflectedConfiguration framework.experimentalRegime


section BoundedRateRecords

set_option backward.isDefEq.respectTransparency false

/-- Journal p. 1416, Fig. 2. A separated calibrated count record excludes
angular invariance without assuming a pre-established angular inequality.
Detector and gate corrections must be included in the stated error bounds. -/
theorem bounded_precession_records_refute_angular_invariance
    (framework : GarwinExperimentFramework T)
    (setup : framework.ParityInferenceSetup)
    (encode : T.CountRate → Real) (budget : RateRecordInference.ErrorBudget)
    (readout : Real × Real) (configuration : RateRecordInference.Configuration)
    (compatible : (RateRecordInference.records budget).RecordFiberAt () readout configuration)
    (forwardMean : configuration.forwardMean =
      encode (framework.angularCountRate framework.selectedAngularDistribution framework.forwardConfiguration))
    (reflectedMean : configuration.reflectedMean =
      encode (framework.angularCountRate framework.selectedAngularDistribution framework.reflectedConfiguration))
    (separated : budget.forward + budget.reflected < |readout.2 - readout.1|) :
    ¬framework.toSymmetryContext.ObservableInvariant
      framework.spaceReflection framework.selectedAngularDistribution := by
  have separation := RateRecordInference.a_separated_inhabited_record_excludes_equal_mean_rates
    budget readout ⟨configuration, compatible⟩ separated
  exact RateRecordInference.a_separated_record_refutes_the_selected_observable_invariance
    framework.toSymmetryContext encode framework.spaceReflection framework.selectedAngularDistribution
    framework.forwardConfiguration framework.reflectedConfiguration budget readout configuration
    separation compatible forwardMean reflectedMean setup.2.1

/-- Journal p. 1416: this is compatibility with the reported ratio band, not
an assertion that the band covers the unknown physical mean with certainty. -/
theorem the_reported_null_ratio_band_contains_equal_and_unequal_mean_rates :
    (RateRecordInference.records ⟨0, 28 / 1000⟩).RecordFiberAt ()
        (1, 989 / 1000) ⟨1, 1, 0, -11 / 1000⟩ ∧
      (RateRecordInference.records ⟨0, 28 / 1000⟩).RecordFiberAt ()
        (1, 989 / 1000) ⟨1, 101 / 100, 0, -21 / 1000⟩ ∧
      (RateRecordInference.Configuration.contrast ⟨1, 1, 0, -11 / 1000⟩ = 0 ∧
        RateRecordInference.Configuration.contrast ⟨1, 101 / 100, 0, -21 / 1000⟩ ≠ 0) := by
  norm_num [PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordFiberAt,
    RateRecordInference.records, RateRecordInference.Configuration.contrast]

theorem the_reported_null_ratio_band_does_not_identify_exact_symmetry :
    ¬∃ value, (RateRecordInference.records ⟨0, 28 / 1000⟩).RecordDeterminesValueAt ()
      (1, 989 / 1000) value := by
  have witnesses := the_reported_null_ratio_band_contains_equal_and_unequal_mean_rates
  have ambiguous := (RateRecordInference.records ⟨0, 28 / 1000⟩).ambiguous_record_does_not_determine_a_value
    () ⟨1, 1, 0, -11 / 1000⟩ ⟨1, 101 / 100, 0, -21 / 1000⟩
    witnesses.1.1 witnesses.2.1.1 (witnesses.1.2.trans witnesses.2.1.2.symm) (by
      norm_num [RateRecordInference.records, RateRecordInference.Configuration.contrast])
  rw [witnesses.1.2] at ambiguous
  exact ambiguous


end BoundedRateRecords

def ParityConservationPredictionCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanResult ->
    framework.StoppedPionControlResult ->
      framework.ParityInferenceSetup ->
        framework.lawInvariantUnder
            framework.selectedWeakDecayLaw framework.spaceReflection ->
          framework.angularCountRate
              framework.selectedAngularDistribution
                framework.forwardConfiguration =
            framework.angularCountRate
              framework.selectedAngularDistribution
                framework.reflectedConfiguration

def ParityViolationInterpretationCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanResult ->
    framework.StoppedPionControlResult ->
      framework.ParityInferenceSetup ->
        framework.toSymmetryContext.ExplicitlyBroken
            framework.selectedWeakDecayLaw framework.spaceReflection ->
          framework.selectedDecayParityViolatedAt
              framework.positivePionDecay framework.experimentalRegime ∧
            framework.selectedDecayParityViolatedAt
              framework.positiveMuonDecay framework.experimentalRegime

def ParityViolationResult
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.toSymmetryContext.ExplicitlyBroken
    framework.selectedWeakDecayLaw framework.spaceReflection ∧
    framework.selectedDecayParityViolatedAt
      framework.positivePionDecay framework.experimentalRegime ∧
    framework.selectedDecayParityViolatedAt
      framework.positiveMuonDecay framework.experimentalRegime

theorem controlled_precession_asymmetry_refutes_parity_invariance
    (framework : GarwinExperimentFramework T)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult)
    (setup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (interpretation : framework.ParityViolationInterpretationCalculation) :
    framework.ParityViolationResult := by
  rcases setup with
    ⟨physical, transforms, parityMap, forwardAdmissible, reflectedAdmissible⟩
  rcases precession with
    ⟨precessionSetup, carried, sampled, observed, distinct, angularDistinct,
      indicated, polarized⟩
  have notInvariant :
      ¬framework.lawInvariantUnder
        framework.selectedWeakDecayLaw framework.spaceReflection := by
    intro invariant
    exact angularDistinct (prediction
      ⟨precessionSetup, carried, sampled, observed, distinct, angularDistinct,
        indicated, polarized⟩ control
      ⟨physical, transforms, parityMap, forwardAdmissible,
        reflectedAdmissible⟩ invariant)
  have broken :
      framework.toSymmetryContext.ExplicitlyBroken
        framework.selectedWeakDecayLaw framework.spaceReflection :=
    ⟨physical, notInvariant⟩
  rcases interpretation
      ⟨precessionSetup, carried, sampled, observed, distinct, angularDistinct,
        indicated, polarized⟩ control
      ⟨physical, transforms, parityMap, forwardAdmissible,
        reflectedAdmissible⟩ broken with
    ⟨pionViolation, muonViolation⟩
  exact
    ⟨broken, pionViolation, muonViolation⟩

/-- Bounded scan records feed the complete selected parity route. The
stopped-pion control, polarization interpretation, physical prediction and
decay-specific interpretation remain independent prerequisites. -/
theorem bounded_scan_and_stopped_pion_control_establish_decay_parity_violation
    (framework : GarwinExperimentFramework T) (encode : T.CountRate → Real)
    (budget : RateRecordInference.ErrorBudget) (readout : Real × Real)
    (configuration : RateRecordInference.Configuration)
    (apparatus : framework.StoppedMuonApparatusResult)
    (scanSetup : framework.PrecessionScanSetup)
    (scan : framework.BoundedPrecessionScanCalculation encode budget readout configuration)
    (polarization : framework.PolarizationInterpretationCalculation)
    (controlSetup : framework.StoppedPionControlSetup)
    (controlCalculation : framework.StoppedPionControlCalculation)
    (controlInterpretation : framework.StoppedPionControlInterpretation)
    (controlScope : framework.StoppedPionControlScope)
    (paritySetup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (interpretation : framework.ParityViolationInterpretationCalculation) :
    framework.ParityViolationResult := by
  have precession := framework.polarization_preservation_and_precession_scan_establish_strong_muon_polarization
    apparatus scanSetup
    (framework.bounded_scan_reconstructs_the_precession_calculation encode budget readout configuration scan)
    polarization
  have control := framework.stopped_pion_null_scan_excludes_only_the_selected_field_alternative
    apparatus controlSetup controlCalculation controlInterpretation controlScope
  exact framework.controlled_precession_asymmetry_refutes_parity_invariance
    precession control paritySetup prediction interpretation


/-! ## Conditional charge-conjugation inference -/

def ImportedChargeConjugationTheorem
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.ParityViolationResult ->
    framework.chargeConjugationViolatedAt
        framework.positivePionDecay framework.experimentalRegime ∧
      framework.chargeConjugationViolatedAt
        framework.positiveMuonDecay framework.experimentalRegime

def DiscreteSymmetryScopeAssessment
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.ParityViolationResult ->
    ¬framework.timeReversalViolationEstablishedAt
        framework.positivePionDecay framework.experimentalRegime ∧
      ¬framework.timeReversalViolationEstablishedAt
        framework.positiveMuonDecay framework.experimentalRegime

def ChargeConjugationResult
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.ParityViolationResult ∧
    framework.chargeConjugationViolatedAt
        framework.positivePionDecay framework.experimentalRegime ∧
      framework.chargeConjugationViolatedAt
        framework.positiveMuonDecay framework.experimentalRegime ∧
      ¬framework.timeReversalViolationEstablishedAt
        framework.positivePionDecay framework.experimentalRegime ∧
      ¬framework.timeReversalViolationEstablishedAt
        framework.positiveMuonDecay framework.experimentalRegime

theorem lee_oehme_yang_theorem_adds_charge_conjugation_violation
    (framework : GarwinExperimentFramework T)
    (parity : framework.ParityViolationResult)
    (importedTheorem : framework.ImportedChargeConjugationTheorem)
    (scope : framework.DiscreteSymmetryScopeAssessment) :
    framework.ChargeConjugationResult := by
  rcases importedTheorem parity with ⟨pionCharge, muonCharge⟩
  rcases scope parity with ⟨noPionTimeReversal, noMuonTimeReversal⟩
  exact
    ⟨parity, pionCharge, muonCharge, noPionTimeReversal,
      noMuonTimeReversal⟩

/-! ## Angular fit and intrinsic-coefficient scope -/

/--
The selected fit route keeps the literal `1 - (1 / 3) cos(theta)` raw curve
before the paper's separate smearing and residual-field qualifications.
-/
def SelectedTheoreticalFitFormulaAt
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.angularDistributionFormulaReadout.selectedFittedDistribution =
      framework.fittedAngularDistribution ∧
    framework.angularDistributionFormulaReadout.selectedTheoreticalCoefficient =
      framework.completePolarizationCoefficient ∧
      framework.angularDistributionFormulaReadout.OneMinusThirdCosThetaAt

def AngularFitSetup (framework : GarwinExperimentFramework T) : Prop :=
  (framework.theoreticalCurveUsesOneMinusThirdCosAt
      framework.fittedAngularDistribution framework.experimentalRegime ∧
    framework.SelectedTheoreticalFitFormulaAt) ∧
  framework.fittedCurveUsesGTwoAt
    framework.fittedAngularDistribution framework.experimentalRegime ∧
  framework.detectorBreadthFoldedIntoFitAt
    framework.fittedAngularDistribution framework.experimentalRegime ∧
  framework.gateSmearingAndDecayFoldedIntoFitAt
    framework.fittedAngularDistribution framework.experimentalRegime ∧
  framework.residualFieldFoldedIntoFitAt
    framework.fittedAngularDistribution framework.residualCyclotronField
      framework.experimentalRegime

/--
The fit setup exposes the actual `1 - (1 / 3) cos(theta)` curve before
the detector, gate, decay, and residual-field qualifications are applied.
-/
theorem angular_fit_setup_retains_one_minus_third_cos_theta_formula
    (framework : GarwinExperimentFramework T)
    (setup : framework.AngularFitSetup) :
    framework.SelectedTheoreticalFitFormulaAt :=
  setup.1.2

/-- The selected precession and fit routes retain both printed formulas. -/
theorem selected_angular_routes_retain_both_printed_forms
    (framework : GarwinExperimentFramework T)
    (precessionSetup : framework.PrecessionScanSetup)
    (fitSetup : framework.AngularFitSetup) :
    framework.angularDistributionFormulaReadout.SourceFormulaAt := by
  have observed :=
    framework.precession_setup_retains_one_plus_a_cos_theta_formula
      precessionSetup
  have fitted :=
    framework.angular_fit_setup_retains_one_minus_third_cos_theta_formula
      fitSetup
  exact ⟨observed.2.2, fitted.2.2⟩

def AngularFitCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanResult ->
    framework.AngularFitSetup ->
      framework.curveFitsPrecessionRecordAt
          framework.fittedAngularDistribution framework.precessionScanRecord
            framework.experimentalRegime ∧
        framework.coefficientLowerBoundEstablishedAt
          framework.asymmetryCoefficient framework.precessionScanRecord
            framework.experimentalRegime ∧
        (framework.completePolarizationAt
            framework.forwardPositiveMuonBeam framework.experimentalRegime ->
          framework.coefficientApproximatelyAt
              framework.completePolarizationCoefficient (-0.33 : Real)
                framework.experimentalRegime ∧
            framework.coefficientUncertaintyAt
              framework.completePolarizationCoefficient 0.03
                framework.experimentalRegime)

def AngularFitScopeAssessment
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanResult ->
    framework.AngularFitSetup ->
      ¬framework.decayTimePolarizationFractionKnownAt
          framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
        ¬framework.exactCoefficientEstablishedAt
          framework.asymmetryCoefficient framework.experimentalRegime

def AngularFitResult (framework : GarwinExperimentFramework T) : Prop :=
  framework.AngularFitSetup ∧
    framework.curveFitsPrecessionRecordAt
        framework.fittedAngularDistribution framework.precessionScanRecord
          framework.experimentalRegime ∧
      framework.coefficientLowerBoundEstablishedAt
        framework.asymmetryCoefficient framework.precessionScanRecord
          framework.experimentalRegime ∧
      (framework.completePolarizationAt
          framework.forwardPositiveMuonBeam framework.experimentalRegime ->
        framework.coefficientApproximatelyAt
            framework.completePolarizationCoefficient (-0.33 : Real)
              framework.experimentalRegime ∧
          framework.coefficientUncertaintyAt
            framework.completePolarizationCoefficient 0.03
              framework.experimentalRegime) ∧
      ¬framework.decayTimePolarizationFractionKnownAt
        framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
      ¬framework.exactCoefficientEstablishedAt
        framework.asymmetryCoefficient framework.experimentalRegime

theorem fitted_curve_yields_only_a_polarization_scoped_asymmetry_coefficient
    (framework : GarwinExperimentFramework T)
    (precession : framework.PrecessionScanResult)
    (setup : framework.AngularFitSetup)
    (calculation : framework.AngularFitCalculation)
    (scope : framework.AngularFitScopeAssessment) :
    framework.AngularFitResult := by
  rcases calculation precession setup with
    ⟨fit, lowerBound, conditionalEstimate⟩
  rcases scope precession setup with ⟨unknownPolarization, notExact⟩
  exact
    ⟨setup, fit, lowerBound, conditionalEstimate, unknownPolarization,
      notExact⟩

/-! ## Finite-accuracy magnetic-moment determinations -/

def MagneticMomentSetup (framework : GarwinExperimentFramework T) : Prop :=
  framework.peakValleyFieldIntervalObservedAt
    framework.precessionScanRecord framework.experimentalRegime ∧
  framework.finiteGateMomentCorrectionAppliedAt
    framework.gateWidthCorrection framework.precessionScanRecord
      framework.experimentalRegime ∧
  framework.correctionApproximatelyAt
    framework.gateWidthCorrection 1.06
      framework.experimentalRegime

def FieldIntervalMomentCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanResult ->
    framework.MagneticMomentSetup ->
      framework.magneticMomentExtractedFromFieldIntervalAt
          framework.positiveMuonMoment framework.precessionScanRecord
            framework.gateWidthCorrection framework.experimentalRegime ∧
        framework.gValueApproximatelyAt
          framework.positiveMuonMoment 2.00 framework.experimentalRegime ∧
        framework.gUncertaintyAt
          framework.positiveMuonMoment 0.10 framework.experimentalRegime ∧
        framework.fieldIntervalRelativeUncertaintyAt
          framework.positiveMuonMoment 0.05 framework.experimentalRegime ∧
        framework.momentUncertaintyDominatedByCarbonFieldAt
          framework.positiveMuonMoment framework.carbonTarget
            framework.experimentalRegime

def TransitMomentCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanResult ->
    framework.MagneticMomentSetup ->
      framework.beamDeflectionEquatesSpinAndCyclotronFrequenciesAt
          framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
        framework.independentGTwoEvidenceAt
          framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
        framework.independentGRelativeAccuracyAt
          framework.forwardPositiveMuonBeam 0.10 framework.experimentalRegime

def MomentPrecisionScope (framework : GarwinExperimentFramework T) : Prop :=
  framework.PrecessionScanResult ->
    framework.MagneticMomentSetup ->
      ¬framework.exactGTwoEstablishedAt
          framework.positiveMuonMoment framework.experimentalRegime ∧
        framework.precisionMagneticResonanceExperimentProposedAt
          framework.experimentalRegime ∧
        ¬framework.precisionMagneticResonanceExperimentPerformedAt
          framework.experimentalRegime

def MagneticMomentResult (framework : GarwinExperimentFramework T) : Prop :=
  framework.MagneticMomentSetup ∧
    framework.magneticMomentExtractedFromFieldIntervalAt
        framework.positiveMuonMoment framework.precessionScanRecord
          framework.gateWidthCorrection framework.experimentalRegime ∧
      framework.gValueApproximatelyAt
        framework.positiveMuonMoment 2.00 framework.experimentalRegime ∧
      framework.gUncertaintyAt
        framework.positiveMuonMoment 0.10 framework.experimentalRegime ∧
      framework.fieldIntervalRelativeUncertaintyAt
        framework.positiveMuonMoment 0.05 framework.experimentalRegime ∧
      framework.momentUncertaintyDominatedByCarbonFieldAt
        framework.positiveMuonMoment framework.carbonTarget
          framework.experimentalRegime ∧
      framework.beamDeflectionEquatesSpinAndCyclotronFrequenciesAt
        framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
      framework.independentGTwoEvidenceAt
        framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
      framework.independentGRelativeAccuracyAt
        framework.forwardPositiveMuonBeam 0.10 framework.experimentalRegime ∧
      ¬framework.exactGTwoEstablishedAt
        framework.positiveMuonMoment framework.experimentalRegime ∧
      framework.precisionMagneticResonanceExperimentProposedAt
        framework.experimentalRegime ∧
      ¬framework.precisionMagneticResonanceExperimentPerformedAt
        framework.experimentalRegime

theorem field_interval_and_transit_precession_give_two_finite_accuracy_moment_routes
    (framework : GarwinExperimentFramework T)
    (precession : framework.PrecessionScanResult)
    (setup : framework.MagneticMomentSetup)
    (fieldCalculation : framework.FieldIntervalMomentCalculation)
    (transitCalculation : framework.TransitMomentCalculation)
    (scope : framework.MomentPrecisionScope) :
    framework.MagneticMomentResult := by
  rcases fieldCalculation precession setup with
    ⟨extracted, approximateG, gUncertainty, fieldAccuracy, uncertaintySource⟩
  rcases transitCalculation precession setup with
    ⟨frequencyMatch, independentEvidence, transitAccuracy⟩
  rcases scope precession setup with ⟨notExact, proposed, notPerformed⟩
  exact
    ⟨setup, extracted, approximateG, gUncertainty, fieldAccuracy,
      uncertaintySource, frequencyMatch, independentEvidence, transitAccuracy,
      notExact, proposed, notPerformed⟩

/-- Only the actually assessed carbon-target field uncertainty is selected. -/
def selectedMuonMomentUncertaintySource
    (source : MuonMomentUncertaintySource) : Prop :=
  source = .carbonTargetMagneticField

/--
Original p. 1417, footnote 9: the approximately five-percent field-interval
error comes principally from imperfect knowledge of the magnetic field in
carbon. The independent transit route has approximately ten-percent
accuracy. Neither result licenses a statistical coverage interpretation.
-/
def toMuonMomentUncertaintyAssessmentContext
    (framework : GarwinExperimentFramework T) :
    UncertaintyAssessmentContext
      T.MagneticMoment T.Record Real MuonMomentUncertaintySource T.Regime where
  resultEstablishedAt := fun moment regime =>
    moment = framework.positiveMuonMoment ∧
      regime = framework.experimentalRegime ∧
        framework.magneticMomentExtractedFromFieldIntervalAt
          moment framework.precessionScanRecord framework.gateWidthCorrection
            regime
  uncertaintyAssignedAt := fun uncertainty moment regime =>
    uncertainty = 0.10 ∧
      framework.gUncertaintyAt moment uncertainty regime ∧
        framework.fieldIntervalRelativeUncertaintyAt moment 0.05 regime
  sourceRelevantAt := fun source assessment moment regime =>
    source = .carbonTargetMagneticField ∧
      assessment = framework.precessionScanRecord ∧
        moment = framework.positiveMuonMoment ∧
          regime = framework.experimentalRegime
  sourceAssessedAt := fun source assessment uncertainty moment regime =>
    source = .carbonTargetMagneticField ∧
      assessment = framework.precessionScanRecord ∧
        uncertainty = 0.10 ∧
          moment = framework.positiveMuonMoment ∧
            regime = framework.experimentalRegime ∧
              framework.momentUncertaintyDominatedByCarbonFieldAt
                moment framework.carbonTarget regime
  resultStableUnderAssessmentAt := fun assessment uncertainty moment regime =>
    assessment = framework.precessionScanRecord ∧
      uncertainty = 0.10 ∧
        moment = framework.positiveMuonMoment ∧
          regime = framework.experimentalRegime ∧
            framework.gValueApproximatelyAt moment 2.00 regime ∧
              framework.independentGTwoEvidenceAt
                  framework.forwardPositiveMuonBeam regime ∧
                framework.independentGRelativeAccuracyAt
                  framework.forwardPositiveMuonBeam 0.10 regime
  sourceUnquantifiedAt := fun _ _ _ _ => False
  statisticalCoverageLicensedAt := fun _ _ _ => False

/--
The observed precession yields an actually inhabited, carbon-field-scoped
uncertainty assessment. The proposed higher-precision resonance experiment
remains unperformed, exact `g = 2` remains unestablished, and no statistical
coverage interpretation follows.
-/
theorem finite_accuracy_moment_realizes_scoped_carbon_field_uncertainty
    (framework : GarwinExperimentFramework T)
    (result : framework.MagneticMomentResult) :
    (framework.toMuonMomentUncertaintyAssessmentContext
      |>.ScopedUncertaintyAssessmentAt
        selectedMuonMomentUncertaintySource framework.precessionScanRecord
          0.10 framework.positiveMuonMoment framework.experimentalRegime) ∧
      ¬(framework.toMuonMomentUncertaintyAssessmentContext
        |>.StatisticallyLicensedUncertaintyAssessmentAt
          selectedMuonMomentUncertaintySource framework.precessionScanRecord
            0.10 framework.positiveMuonMoment framework.experimentalRegime) ∧
        ¬framework.exactGTwoEstablishedAt
            framework.positiveMuonMoment framework.experimentalRegime ∧
          framework.precisionMagneticResonanceExperimentProposedAt
              framework.experimentalRegime ∧
            ¬framework.precisionMagneticResonanceExperimentPerformedAt
              framework.experimentalRegime := by
  rcases result with
    ⟨_setup, extracted, approximate, assigned, fieldUncertainty, dominated,
      _frequencyMatch, independent, transitAccuracy, notExact, proposed,
      notPerformed⟩
  have selectedSources :
      framework.toMuonMomentUncertaintyAssessmentContext
        |>.SelectedSourcesAssessedAt
          selectedMuonMomentUncertaintySource framework.precessionScanRecord
            0.10 framework.positiveMuonMoment
              framework.experimentalRegime := by
    constructor
    · constructor
      · exact ⟨.carbonTargetMagneticField, rfl⟩
      · intro source selected
        exact ⟨selected, rfl, rfl, rfl⟩
    · intro source selected
      exact ⟨selected, rfl, rfl, rfl, rfl, dominated⟩
  have scopedAssessment :
      framework.toMuonMomentUncertaintyAssessmentContext
        |>.ScopedUncertaintyAssessmentAt
          selectedMuonMomentUncertaintySource framework.precessionScanRecord
            0.10 framework.positiveMuonMoment framework.experimentalRegime :=
    ⟨⟨rfl, rfl, extracted⟩,
      ⟨rfl, assigned, fieldUncertainty⟩,
      selectedSources,
      ⟨rfl, rfl, rfl, rfl, approximate, independent, transitAccuracy⟩⟩
  refine ⟨scopedAssessment, ?_, notExact, proposed, notPerformed⟩
  intro licensed
  exact licensed.2

/-! ## Detector rotation and qualified spin assessment -/

def RotationCheckSetup (framework : GarwinExperimentFramework T) : Prop :=
  framework.detectorShiftedByAngleAt
    framework.rotatedDetectorConfiguration framework.detectorRotationAngle
      framework.experimentalRegime ∧
  framework.angleApproximatelyDegreesAt
    framework.detectorRotationAngle 35
      framework.experimentalRegime ∧
  framework.precessionCurveShiftObservedAt
    framework.rotatedCounterRecord framework.precessionShiftAngle
      framework.experimentalRegime

def RotationCheckCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.MagneticMomentResult ->
    framework.RotationCheckSetup ->
      framework.angleApproximatelyDegreesAt
          framework.precessionShiftAngle 37 framework.experimentalRegime ∧
        framework.shiftMatchesDetectorRotationAt
          framework.precessionShiftAngle framework.detectorRotationAngle
            framework.experimentalRegime ∧
        framework.distributionHasTwoPiSymmetryAt
          framework.selectedAngularDistribution framework.experimentalRegime ∧
        framework.momentSignEstablishedAt
          framework.positiveMuonMoment framework.experimentalRegime

def SpinAssessment (framework : GarwinExperimentFramework T) : Prop :=
  framework.MagneticMomentResult ->
    framework.RotationCheckSetup ->
      framework.spinOneHalfVeryStronglyProbableAt
          framework.positiveMuon framework.experimentalRegime ∧
        ¬framework.spinOneHalfEstablishedAt
          framework.positiveMuon framework.experimentalRegime

def RotationAndSpinResult
    (framework : GarwinExperimentFramework T) : Prop :=
    framework.RotationCheckSetup ∧
    framework.angleApproximatelyDegreesAt
        framework.precessionShiftAngle 37 framework.experimentalRegime ∧
      framework.shiftMatchesDetectorRotationAt
        framework.precessionShiftAngle framework.detectorRotationAngle
          framework.experimentalRegime ∧
      framework.distributionHasTwoPiSymmetryAt
        framework.selectedAngularDistribution framework.experimentalRegime ∧
      framework.momentSignEstablishedAt
        framework.positiveMuonMoment framework.experimentalRegime ∧
      framework.spinOneHalfVeryStronglyProbableAt
        framework.positiveMuon framework.experimentalRegime ∧
      ¬framework.spinOneHalfEstablishedAt
        framework.positiveMuon framework.experimentalRegime

theorem rotated_counter_checks_periodicity_and_sign_without_proving_spin
    (framework : GarwinExperimentFramework T)
    (moment : framework.MagneticMomentResult)
    (setup : framework.RotationCheckSetup)
    (calculation : framework.RotationCheckCalculation)
    (assessment : framework.SpinAssessment) :
    framework.RotationAndSpinResult := by
  rcases calculation moment setup with
    ⟨shiftAngle, matchedShift, periodic, sign⟩
  rcases assessment moment setup with ⟨probable, notEstablished⟩
  exact
    ⟨setup, shiftAngle, matchedShift, periodic, sign, probable,
      notEstablished⟩

/-! ## Two-component-neutrino comparison -/

def ModelComparisonSetup (framework : GarwinExperimentFramework T) : Prop :=
  framework.twoComponentNeutrinoModelProposedAt
    framework.highEnergyRegime ∧
  framework.highEnergyThresholdSelectedAt
    framework.highEnergyElectronThreshold framework.highEnergyRegime ∧
  framework.thresholdMeVAt
    framework.highEnergyElectronThreshold 35 framework.highEnergyRegime

def ModelComparisonCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.AngularFitResult ->
    framework.ModelComparisonSetup ->
      framework.modelPredictsRatioAt
          framework.predictedHighEnergyRatio framework.highEnergyRegime ∧
        framework.ratioApproximatelyAt
          framework.predictedHighEnergyRatio 2.5 framework.highEnergyRegime ∧
        framework.ratioObservedAt
          framework.highEnergyRecord framework.observedHighEnergyRatio
            framework.highEnergyRegime ∧
        framework.ratioApproximatelyAt
          framework.observedHighEnergyRatio 1.92 framework.highEnergyRegime ∧
        framework.ratioUncertaintyAt
          framework.observedHighEnergyRatio 0.19 framework.highEnergyRegime ∧
        framework.ratiosAgreeApproximatelyAt
          framework.predictedHighEnergyRatio framework.observedHighEnergyRatio
            framework.highEnergyRegime

def ProofNoteModelAssessment
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.AngularFitResult ->
    framework.ModelComparisonSetup ->
      framework.proofNoteEnergyDependenceObservedAt
          framework.highEnergyRecord framework.highEnergyRegime ∧
        framework.proofNoteEnergyDependenceValuesAt
          framework.highEnergyRecord 1.80 0.07 1.84 0.11 2.20 0.10
            framework.highEnergyRegime ∧
        framework.proofNoteRoughlyAgreesWithModelAt
          framework.highEnergyRecord framework.highEnergyRegime ∧
        ¬framework.exactModelAgreementEstablishedAt
          framework.highEnergyRegime ∧
        ¬framework.modelUniquelyConfirmedAt framework.highEnergyRegime

def ModelComparisonResult
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.ModelComparisonSetup ∧
    framework.modelPredictsRatioAt
        framework.predictedHighEnergyRatio framework.highEnergyRegime ∧
      framework.ratioApproximatelyAt
        framework.predictedHighEnergyRatio 2.5 framework.highEnergyRegime ∧
      framework.ratioObservedAt
        framework.highEnergyRecord framework.observedHighEnergyRatio
          framework.highEnergyRegime ∧
      framework.ratioApproximatelyAt
        framework.observedHighEnergyRatio 1.92 framework.highEnergyRegime ∧
      framework.ratioUncertaintyAt
        framework.observedHighEnergyRatio 0.19 framework.highEnergyRegime ∧
      framework.ratiosAgreeApproximatelyAt
        framework.predictedHighEnergyRatio framework.observedHighEnergyRatio
          framework.highEnergyRegime ∧
      framework.proofNoteEnergyDependenceObservedAt
        framework.highEnergyRecord framework.highEnergyRegime ∧
      framework.proofNoteEnergyDependenceValuesAt
        framework.highEnergyRecord 1.80 0.07 1.84 0.11 2.20 0.10
          framework.highEnergyRegime ∧
      framework.proofNoteRoughlyAgreesWithModelAt
        framework.highEnergyRecord framework.highEnergyRegime ∧
      ¬framework.exactModelAgreementEstablishedAt framework.highEnergyRegime ∧
      ¬framework.modelUniquelyConfirmedAt framework.highEnergyRegime

theorem high_energy_ratios_give_approximate_not_unique_model_support
    (framework : GarwinExperimentFramework T)
    (fit : framework.AngularFitResult)
    (setup : framework.ModelComparisonSetup)
    (calculation : framework.ModelComparisonCalculation)
    (assessment : framework.ProofNoteModelAssessment) :
    framework.ModelComparisonResult := by
  rcases calculation fit setup with
    ⟨predicted, predictedValue, observed, observedValue, observedUncertainty,
      agreement⟩
  rcases assessment fit setup with
    ⟨energyDependence, proofNoteValues, roughAgreement, notExact, notUnique⟩
  exact
    ⟨setup, predicted, predictedValue, observed, observedValue,
      observedUncertainty, agreement, energyDependence, proofNoteValues,
      roughAgreement, notExact, notUnique⟩

/-! ## Negative-muon and target-material extensions -/

def ExtensionSetup (framework : GarwinExperimentFramework T) : Prop :=
  framework.beamStoppedInTargetAt
    framework.negativeMuonBeam framework.carbonTarget
      framework.negativeMuonRegime ∧
  framework.beamStoppedInTargetAt
    framework.forwardPositiveMuonBeam framework.polyethyleneTarget
      framework.materialComparisonRegime ∧
  framework.beamStoppedInTargetAt
    framework.forwardPositiveMuonBeam framework.calciumTarget
      framework.materialComparisonRegime ∧
  framework.beamStoppedInTargetAt
    framework.forwardPositiveMuonBeam framework.emulsionTarget
      framework.materialComparisonRegime

def ExtensionCalculation
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusResult ->
    framework.ExtensionSetup ->
      framework.negativeMuonAsymmetryObservedAt
          framework.negativeMuonRecord framework.negativeMuonRegime ∧
      framework.negativeMuonAsymmetryCoefficientApproximatelyAt
        framework.negativeMuonRecord (-(1 : Real) / 20)
          framework.negativeMuonRegime ∧
      framework.negativeMuonAsymmetryMuchSmallerAt
        framework.negativeMuonRecord framework.negativeMuonRegime ∧
      framework.negativeMuonAsymmetryPeaksBackwardAt
        framework.negativeMuonRecord framework.negativeMuonRegime ∧
      framework.negativeMomentEstablishedAt
        framework.negativeMuonMoment framework.negativeMuonRegime ∧
      framework.negativeMomentMagnitudeRoughlyAgreesAt
        framework.negativeMuonMoment framework.positiveMuonMoment
          framework.negativeMuonRegime ∧
      framework.materialHasLargeAsymmetryAt
        framework.polyethyleneTarget framework.materialComparisonRegime ∧
      framework.materialHasLargeAsymmetryAt
        framework.calciumTarget framework.materialComparisonRegime ∧
      framework.emulsionAsymmetryAboutHalfCarbonAt
        framework.emulsionTarget framework.carbonTarget
          framework.materialComparisonRegime ∧
      framework.emulsionPeakValleyRatioAt
        framework.materialComparisonRecord 1.40 0.07
          framework.materialComparisonRegime

def ExtensionScopeAssessment
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.StoppedMuonApparatusResult ->
    framework.ExtensionSetup ->
      ¬framework.targetIndependentAsymmetryAt
          framework.materialComparisonRegime ∧
        framework.polarizedMuonsProposedAsMaterialProbeAt
          framework.materialComparisonRegime

def ExtensionResult (framework : GarwinExperimentFramework T) : Prop :=
  framework.ExtensionSetup ∧
    framework.negativeMuonAsymmetryObservedAt
        framework.negativeMuonRecord framework.negativeMuonRegime ∧
      framework.negativeMuonAsymmetryCoefficientApproximatelyAt
        framework.negativeMuonRecord (-(1 : Real) / 20)
          framework.negativeMuonRegime ∧
      framework.negativeMuonAsymmetryMuchSmallerAt
        framework.negativeMuonRecord framework.negativeMuonRegime ∧
      framework.negativeMuonAsymmetryPeaksBackwardAt
        framework.negativeMuonRecord framework.negativeMuonRegime ∧
      framework.negativeMomentEstablishedAt
        framework.negativeMuonMoment framework.negativeMuonRegime ∧
      framework.negativeMomentMagnitudeRoughlyAgreesAt
        framework.negativeMuonMoment framework.positiveMuonMoment
          framework.negativeMuonRegime ∧
      framework.materialHasLargeAsymmetryAt
        framework.polyethyleneTarget framework.materialComparisonRegime ∧
      framework.materialHasLargeAsymmetryAt
        framework.calciumTarget framework.materialComparisonRegime ∧
      framework.emulsionAsymmetryAboutHalfCarbonAt
        framework.emulsionTarget framework.carbonTarget
          framework.materialComparisonRegime ∧
      framework.emulsionPeakValleyRatioAt
        framework.materialComparisonRecord 1.40 0.07
          framework.materialComparisonRegime ∧
      ¬framework.targetIndependentAsymmetryAt
        framework.materialComparisonRegime ∧
      framework.polarizedMuonsProposedAsMaterialProbeAt
        framework.materialComparisonRegime

theorem negative_muons_and_materials_retain_target_dependent_scope
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (setup : framework.ExtensionSetup)
    (calculation : framework.ExtensionCalculation)
    (scope : framework.ExtensionScopeAssessment) :
    framework.ExtensionResult := by
  rcases calculation apparatus setup with
    ⟨negativeAsymmetry, negativeCoefficient, smaller, backward, negativeMoment,
      magnitude, polyethylene, calcium, emulsion, emulsionRatio⟩
  rcases scope apparatus setup with ⟨notIndependent, proposedProbe⟩
  exact
    ⟨setup, negativeAsymmetry, negativeCoefficient, smaller, backward,
      negativeMoment, magnitude, polyethylene, calcium, emulsion,
      emulsionRatio, notIndependent, proposedProbe⟩

/-! ## Performed precession intervention -/

def toPerformedPrecessionInterventionContext
    (framework : GarwinExperimentFramework T) :
    PerformedInterventionContext
      T.Field GLWPrecessionOutcome T.Apparatus T.Intervention T.Regime where
  toInterventionContext :=
    { observedTogether := fun field outcome background regime =>
        field = framework.verticalPrecessionField ∧
          outcome = .precessedPattern ∧
            background = framework.selectedApparatus ∧
              regime = framework.experimentalRegime ∧
                framework.currentDependentAsymmetryObservedAt
                  framework.precessionScanRecord framework.forwardCountRate
                    framework.reflectedCountRate regime
      baselinePossible := fun outcome background regime =>
        outcome = .zeroFieldPattern ∧
          background = framework.selectedApparatus ∧
            regime = framework.experimentalRegime ∧
              framework.zeroFieldSamplesSelectedAngleAt
                framework.zeroVerticalField framework.zeroFieldConfiguration
                  regime
      setsCause := fun intervention field =>
        intervention = framework.fieldScanIntervention ∧
          field = framework.verticalPrecessionField
      interventionAvailableAt := fun intervention background regime =>
        intervention = framework.fieldScanIntervention ∧
          background = framework.selectedApparatus ∧
            regime = framework.experimentalRegime ∧
              framework.performsAt
                framework.delayedElectronProcedure background intervention
                  framework.forwardPositiveMuonBeam
                    framework.transportedPolarizedState
                      framework.transportedPolarizedState
                        framework.precessionScanRecord regime
      relevantBackgroundPreservedAt :=
        fun intervention background regime =>
          intervention = framework.fieldScanIntervention ∧
            background = framework.selectedApparatus ∧
              regime = framework.experimentalRegime ∧
                framework.precessionCarriesDistributionWithSpinAt
                  framework.selectedAngularDistribution
                    framework.selectedMuonSpin
                      framework.verticalPrecessionField regime
      alternativeOutcomeChannelsControlledAt :=
        fun intervention outcome background regime =>
          intervention = framework.fieldScanIntervention ∧
            outcome = .precessedPattern ∧
              background = framework.selectedApparatus ∧
                regime = framework.experimentalRegime ∧
                  framework.stoppedPionControlExcludesSelectedFieldAlternativeAt
                    framework.stoppedPionControlRecord regime ∧
                    ¬framework.everyCountingArtifactExcludedAt regime
      underInterventionPossible :=
        fun intervention outcome background regime =>
          intervention = framework.fieldScanIntervention ∧
            outcome = .precessedPattern ∧
              background = framework.selectedApparatus ∧
                regime = framework.experimentalRegime ∧
                  framework.currentDependentAsymmetryObservedAt
                    framework.precessionScanRecord framework.forwardCountRate
                      framework.reflectedCountRate regime ∧
                    framework.countRatesDistinctAt
                      framework.forwardCountRate framework.reflectedCountRate
                        regime }
  interventionPerformedAt := fun intervention background regime =>
    intervention = framework.fieldScanIntervention ∧
      background = framework.selectedApparatus ∧
        regime = framework.experimentalRegime ∧
          framework.currentScanSamplesAngularDistributionAt
            framework.precessionScanProcedure
              framework.selectedAngularDistribution
                framework.selectedMagnetizingCurrent regime

def PerformedPrecessionInfluenceResult
    (framework : GarwinExperimentFramework T) : Prop :=
  (framework.toPerformedPrecessionInterventionContext
      |>.ObservedAssociationAt framework.verticalPrecessionField
        .precessedPattern framework.experimentalRegime) ∧
    (framework.toPerformedPrecessionInterventionContext
      |>.PerformedInterventionallyInfluencesAt
        framework.verticalPrecessionField .precessedPattern
          framework.experimentalRegime)

theorem precession_scan_and_stopped_pion_control_realize_performed_influence
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult) :
    framework.PerformedPrecessionInfluenceResult := by
  rcases precession with
    ⟨precessionSetup, carried, sampled, observed, distinct,
      _angularDistinct, _indicated, _polarized⟩
  rcases precessionSetup with
    ⟨_transport, _stopping, ⟨_form, _formula⟩, zeroField, _precesses,
      _currentControl⟩
  rcases apparatus with ⟨_apparatusSetup, _gated, performedDetection⟩
  rcases control with
    ⟨_controlSetup, _rate, _isotropic, _ratio, _ratioUncertainty,
      _nullResult, _onlyEffect, selectedAlternativeExcluded,
        openArtifactScope⟩
  have association :
      framework.toPerformedPrecessionInterventionContext
        |>.ObservedAssociationAt framework.verticalPrecessionField
          .precessedPattern framework.experimentalRegime :=
    ⟨framework.selectedApparatus,
      rfl, rfl, rfl, rfl, observed⟩
  have influence :=
    performed_controlled_outcome_change_realizes_performed_influence
      framework.toPerformedPrecessionInterventionContext
        framework.verticalPrecessionField .precessedPattern
          framework.experimentalRegime framework.selectedApparatus
            framework.fieldScanIntervention
      ⟨rfl, rfl⟩
      ⟨rfl, rfl, rfl, sampled⟩
      ⟨rfl, rfl, rfl, performedDetection⟩
      ⟨rfl, rfl, rfl, carried⟩
      ⟨rfl, rfl, rfl, rfl, selectedAlternativeExcluded,
        openArtifactScope⟩
      (Or.inr
        ⟨⟨rfl, rfl, rfl, rfl, observed, distinct⟩,
          by
            intro baseline
            cases baseline.1⟩)
  exact ⟨association, influence⟩

theorem performed_precession_influence_exposes_performed_influence
    (framework : GarwinExperimentFramework T)
    (result : framework.PerformedPrecessionInfluenceResult) :
    (framework.toPerformedPrecessionInterventionContext
      |>.PerformedInterventionallyInfluencesAt
        framework.verticalPrecessionField .precessedPattern
          framework.experimentalRegime) :=
  result.2

/-! ## Complete qualified assessment -/

def CompletePaperResult (framework : GarwinExperimentFramework T) : Prop :=
  framework.DecayProposalResult ∧
    framework.StoppedMuonApparatusResult ∧
    framework.PrecessionScanResult ∧
    framework.StoppedPionControlResult ∧
    framework.PerformedPrecessionInfluenceResult ∧
    framework.ParityViolationResult ∧
    framework.ChargeConjugationResult ∧
    framework.AngularFitResult ∧
    framework.MagneticMomentResult ∧
    framework.RotationAndSpinResult ∧
    framework.ModelComparisonResult ∧
    framework.ExtensionResult

theorem independent_routes_establish_complete_qualified_assessment
    (framework : GarwinExperimentFramework T)
    (proposal : framework.DecayProposalResult)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult)
    (causalInfluence : framework.PerformedPrecessionInfluenceResult)
    (parity : framework.ParityViolationResult)
    (charge : framework.ChargeConjugationResult)
    (fit : framework.AngularFitResult)
    (moment : framework.MagneticMomentResult)
    (rotation : framework.RotationAndSpinResult)
    (model : framework.ModelComparisonResult)
    (extensions : framework.ExtensionResult) :
    framework.CompletePaperResult :=
  ⟨proposal, apparatus, precession, control, causalInfluence, parity, charge,
    fit, moment, rotation, model, extensions⟩

/-! ## Cross-layer adapters -/

theorem apparatus_result_realizes_performed_delayed_measurement
    (framework : GarwinExperimentFramework T)
    (result : framework.StoppedMuonApparatusResult) :
    framework.performsAt
      framework.delayedElectronProcedure framework.selectedApparatus
        framework.fieldScanIntervention framework.forwardPositiveMuonBeam
          framework.transportedPolarizedState
            framework.transportedPolarizedState framework.precessionScanRecord
              framework.experimentalRegime :=
  result.2.2

theorem precession_result_realizes_recorded_asymmetry
    (framework : GarwinExperimentFramework T)
    (result : framework.PrecessionScanResult) :
    framework.recordIndicatesAt
      framework.precessionScanRecord framework.asymmetryQuantity
        framework.largeAsymmetryValue framework.experimentalRegime :=
  result.2.2.2.2.2.2.1

def toModelExclusionContext (framework : GarwinExperimentFramework T) :
    ModelExclusionContext GLWHypothesis T.Record T.Regime where
  modelEvidence :=
    { accessible := fun record regime =>
        record = framework.precessionScanRecord ∧
          regime = framework.experimentalRegime
      obtains := fun record regime =>
        record = framework.precessionScanRecord ∧
          regime = framework.experimentalRegime ∧
            framework.gatedElectronRecordObtainedAt
              record framework.forwardPositiveMuonBeam framework.carbonTarget
                framework.delayedGate framework.electronEnergyThreshold regime
      supportsModel := fun record hypothesis regime =>
        record = framework.precessionScanRecord ∧
          regime = framework.experimentalRegime ∧
            match hypothesis with
            | .parityConserving =>
                framework.toSymmetryContext.PhysicalSymmetry
                  framework.selectedWeakDecayLaw framework.spaceReflection
            | .parityViolating =>
                framework.selectedDecayParityViolatedAt
                  framework.positiveMuonDecay regime
            | .twoComponentNeutrino =>
                framework.proofNoteRoughlyAgreesWithModelAt record regime }
  rulesOutModel := fun record hypothesis regime =>
    record = framework.precessionScanRecord ∧
      regime = framework.experimentalRegime ∧
        hypothesis = .parityConserving ∧
          framework.toSymmetryContext.ExplicitlyBroken
            framework.selectedWeakDecayLaw framework.spaceReflection

theorem parity_result_discriminates_conserving_and_violating_hypotheses
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (result : framework.ParityViolationResult) :
    framework.toModelExclusionContext.Discriminates
      framework.precessionScanRecord .parityViolating .parityConserving
        framework.experimentalRegime ∧
      framework.toModelExclusionContext.rulesOutModel
        framework.precessionScanRecord .parityConserving
          framework.experimentalRegime := by
  rcases result with ⟨broken, _pion, muon⟩
  rcases precession with
    ⟨precessionSetup, _carried, _sampled, _observed, _distinct,
      _angularDistinct, indicated, _polarized⟩
  rcases precessionSetup with
    ⟨_transport, _stopping, ⟨_form, _formula⟩, _zero, _field, _current⟩
  have gated := apparatus.2.1
  have violatingSupport :
      framework.toModelExclusionContext.SupportsModel
        framework.precessionScanRecord .parityViolating
          framework.experimentalRegime := by
    exact
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, gated⟩, ⟨rfl, rfl, muon⟩⟩
  have conservingUnsupported :
      ¬framework.toModelExclusionContext.SupportsModel
        framework.precessionScanRecord .parityConserving
          framework.experimentalRegime := by
    intro support
    exact broken.2 support.2.2.2.2.2
  exact
    ⟨Or.inl ⟨violatingSupport, conservingUnsupported⟩,
      ⟨rfl, rfl, rfl, broken⟩⟩

def toExperimentalInferenceContext
    (framework : GarwinExperimentFramework T) :
    ExperimentalInferenceContext
      T.Experiment T.Record GLWExperimentalControl T.Record T.Value
        GLWControlResult GLWArtifactAlternative T.Decay T.Regime where
  experimentAdmissibleAt := fun experiment regime =>
    experiment = framework.selectedExperiment ∧
      regime = framework.experimentalRegime ∧
        framework.validity.validAt framework.selectedDescription regime
  calibrationPerformedAt := fun calibration experiment regime =>
    calibration = framework.precessionScanRecord ∧
      experiment = framework.selectedExperiment ∧
        regime = framework.experimentalRegime ∧
          framework.currentScanSamplesAngularDistributionAt
            framework.precessionScanProcedure
              framework.selectedAngularDistribution
                framework.selectedMagnetizingCurrent regime
  calibrationAppliesToAt := fun calibration experiment record regime =>
    calibration = framework.precessionScanRecord ∧
      experiment = framework.selectedExperiment ∧
        record = framework.precessionScanRecord ∧
          regime = framework.experimentalRegime ∧
            framework.precessionCarriesDistributionWithSpinAt
              framework.selectedAngularDistribution framework.selectedMuonSpin
                framework.verticalPrecessionField regime
  recordObtainedAt := fun experiment record regime =>
    experiment = framework.selectedExperiment ∧
      record = framework.precessionScanRecord ∧
        regime = framework.experimentalRegime ∧
          framework.gatedElectronRecordObtainedAt
            record framework.forwardPositiveMuonBeam framework.carbonTarget
              framework.delayedGate framework.electronEnergyThreshold regime
  recordIndicatesAt := fun record value regime =>
    framework.recordIndicatesAt
      record framework.asymmetryQuantity value regime
  controlResultObservedAt := fun control result experiment regime =>
    match control, result with
    | .stoppedPionControl, .noCurrentDependence =>
        experiment = framework.selectedExperiment ∧
          regime = framework.experimentalRegime ∧
            framework.noCurrentDependenceObservedAt
              framework.stoppedPionControlRecord regime
  alternativeConsideredAt := fun alternative experiment value regime =>
    alternative = .fieldInducedCountingChange ∧
      experiment = framework.selectedExperiment ∧
        value = framework.largeAsymmetryValue ∧
          regime = framework.experimentalRegime ∧
            framework.selectedFieldCountingAlternativeConsideredAt regime
  controlExcludesAlternativeAt :=
    fun control result alternative experiment value regime =>
      match control, result, alternative with
      | .stoppedPionControl, .noCurrentDependence,
          .fieldInducedCountingChange =>
          experiment = framework.selectedExperiment ∧
            value = framework.largeAsymmetryValue ∧
              regime = framework.experimentalRegime ∧
                framework.stoppedPionControlExcludesSelectedFieldAlternativeAt
                  framework.stoppedPionControlRecord regime
  interpretationAdmissibleAt := fun record value decay regime =>
    record = framework.precessionScanRecord ∧
      value = framework.largeAsymmetryValue ∧
        decay = framework.positiveMuonDecay ∧
          regime = framework.experimentalRegime ∧
            framework.toSymmetryContext.ExplicitlyBroken
              framework.selectedWeakDecayLaw framework.spaceReflection
  phenomenonDetectedAt := framework.selectedDecayParityViolatedAt

def selectedGLWArtifactAlternative
    (alternative : GLWArtifactAlternative) : Prop :=
  alternative = .fieldInducedCountingChange

theorem parity_result_realizes_controlled_experimental_detection
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult)
    (result : framework.ParityViolationResult) :
    framework.toExperimentalInferenceContext
      |>.EstablishedControlledDetectionAt
        selectedGLWArtifactAlternative framework.selectedExperiment
          framework.precessionScanRecord framework.precessionScanRecord
            framework.largeAsymmetryValue framework.positiveMuonDecay
              framework.experimentalRegime := by
  rcases result with ⟨broken, _pion, muon⟩
  rcases precession with
    ⟨precessionSetup, carried, sampled, _observed, _distinct,
      _angularDistinct, indicated, _polarized⟩
  rcases precessionSetup with
    ⟨_transport, _stopping, ⟨_form, _formula⟩, _zero, _field, _current⟩
  rcases apparatus with ⟨apparatusSetup, gated, _performed⟩
  rcases apparatusSetup with
    ⟨valid, _prepared, _formed, _stopped, _tagged, _gate, _gateWindow,
      _threshold, _thresholdValue⟩
  rcases control with
    ⟨controlSetup, _rate, _isotropic, _ratio, _ratioUncertainty, nullResult,
      _onlyEffect, excluded, _notEvery⟩
  have considered := controlSetup.2.2.2
  have experimentAdmissible :
      framework.toExperimentalInferenceContext.experimentAdmissibleAt
        framework.selectedExperiment framework.experimentalRegime :=
    ⟨rfl, rfl, valid⟩
  have calibrated :
      framework.toExperimentalInferenceContext.CalibratedReadoutAt
        framework.selectedExperiment framework.precessionScanRecord
          framework.precessionScanRecord framework.largeAsymmetryValue
            framework.experimentalRegime :=
    ⟨experimentAdmissible,
      ⟨rfl, rfl, rfl, sampled⟩,
      ⟨rfl, rfl, rfl, rfl, carried⟩,
      ⟨rfl, rfl, rfl, gated⟩,
      indicated⟩
  have selectedExclusions :
      framework.toExperimentalInferenceContext.SelectedAlternativesExcludedAt
        selectedGLWArtifactAlternative framework.selectedExperiment
          framework.largeAsymmetryValue framework.experimentalRegime := by
    constructor
    · constructor
      · exact ⟨.fieldInducedCountingChange, rfl⟩
      · intro alternative selected
        exact ⟨selected, rfl, rfl, rfl, considered⟩
    · intro alternative selected
      cases selected
      exact
        ⟨.stoppedPionControl, .noCurrentDependence,
          ⟨⟨rfl, rfl, rfl, rfl, considered⟩,
            ⟨experimentAdmissible, ⟨rfl, rfl, nullResult⟩⟩,
            ⟨rfl, rfl, rfl, excluded⟩⟩⟩
  have controlled :
      framework.toExperimentalInferenceContext.ControlledCalibratedReadoutAt
        selectedGLWArtifactAlternative framework.selectedExperiment
          framework.precessionScanRecord framework.precessionScanRecord
            framework.largeAsymmetryValue framework.experimentalRegime :=
    ⟨calibrated, selectedExclusions⟩
  exact
    framework.toExperimentalInferenceContext
      |>.controlled_calibrated_readout_with_bridges_establishes_detection
        selectedGLWArtifactAlternative framework.selectedExperiment
          framework.precessionScanRecord framework.precessionScanRecord
            framework.largeAsymmetryValue framework.positiveMuonDecay
              framework.experimentalRegime controlled
                (by
                  intro _controlled
                  exact ⟨rfl, rfl, rfl, rfl, broken⟩)
                (by
                  intro _admissible
                  exact muon)

theorem parity_result_realizes_controlled_symmetry_falsification
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult)
    (setup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.ParityViolationResult) :
    ControlledSymmetryFalsificationAt
      framework.toExperimentalInferenceContext framework.toSymmetryContext
        selectedGLWArtifactAlternative framework.selectedExperiment
          framework.precessionScanRecord framework.precessionScanRecord
            framework.largeAsymmetryValue framework.positiveMuonDecay
              framework.selectedWeakDecayLaw framework.spaceReflection
                framework.selectedAngularDistribution
                  framework.forwardConfiguration framework.reflectedConfiguration
                    framework.experimentalRegime := by
  have established :=
    framework.parity_result_realizes_controlled_experimental_detection
      apparatus precession control result
  rcases setup with
    ⟨physical, transforms, parityMap, forwardAdmissible,
      reflectedAdmissible⟩
  have precessionResult := precession
  rcases precession with
    ⟨_precessionSetup, _carried, _sampled, _observed, _distinct,
      angularDistinct, _indicated, _polarized⟩
  have invariantPrediction :
      InvariantLawPredictsEqualSelectedValuesAt
        framework.toSymmetryContext framework.selectedWeakDecayLaw
          framework.spaceReflection framework.selectedAngularDistribution
            framework.forwardConfiguration framework.reflectedConfiguration
              framework.experimentalRegime :=
    ⟨transforms, forwardAdmissible, reflectedAdmissible,
      fun invariant => prediction precessionResult control
        ⟨physical, transforms, parityMap, forwardAdmissible,
          reflectedAdmissible⟩ invariant⟩
  have distinction :
      ControlledDetectionDistinguishesSelectedValuesAt
        framework.toExperimentalInferenceContext framework.toSymmetryContext
          selectedGLWArtifactAlternative framework.selectedExperiment
            framework.precessionScanRecord framework.precessionScanRecord
              framework.largeAsymmetryValue framework.positiveMuonDecay
                framework.selectedAngularDistribution
                  framework.forwardConfiguration framework.reflectedConfiguration
                    framework.experimentalRegime :=
    fun _established => angularDistinct
  exact
    controlled_distinction_refutes_invariant_physical_symmetry
      framework.toExperimentalInferenceContext framework.toSymmetryContext
        selectedGLWArtifactAlternative framework.selectedExperiment
          framework.precessionScanRecord framework.precessionScanRecord
            framework.largeAsymmetryValue framework.positiveMuonDecay
              framework.selectedWeakDecayLaw framework.spaceReflection
                framework.selectedAngularDistribution
                  framework.forwardConfiguration framework.reflectedConfiguration
                    framework.experimentalRegime established physical
                      invariantPrediction distinction

/-! ## Shared controlled-symmetry technical framework -/

def toControlledSymmetryFalsificationContext
    (framework : GarwinExperimentFramework T) :
    ControlledSymmetryFalsificationContext
      T.Experiment T.Record GLWExperimentalControl T.Record T.Value
        GLWControlResult GLWArtifactAlternative T.Decay T.Transformation T.Law
          T.AngularConfiguration T.Distribution T.CountRate T.Regime where
  selectedAlternative := selectedGLWArtifactAlternative
  selectedExperiment := framework.selectedExperiment
  selectedCalibration := framework.precessionScanRecord
  selectedRecord := framework.precessionScanRecord
  selectedReadout := framework.largeAsymmetryValue
  selectedPhenomenon := framework.positiveMuonDecay
  selectedLaw := framework.selectedWeakDecayLaw
  selectedTransformation := framework.spaceReflection
  selectedObservable := framework.selectedAngularDistribution
  selectedInitialState := framework.forwardConfiguration
  selectedTransformedState := framework.reflectedConfiguration
  selectedRegime := framework.experimentalRegime
  experimental := framework.toExperimentalInferenceContext
  symmetry := framework.toSymmetryContext

def controlledSymmetryFalsificationModel
    (framework : GarwinExperimentFramework T) :
    ControlledSymmetryFalsificationModel
      T.Experiment T.Record GLWExperimentalControl T.Record T.Value
        GLWControlResult GLWArtifactAlternative T.Decay T.Transformation T.Law
          T.AngularConfiguration T.Distribution T.CountRate T.Regime :=
  framework.toControlledSymmetryFalsificationContext.selectedModel

theorem controlled_symmetry_falsification_model_retains_glw_semantics
    (framework : GarwinExperimentFramework T) :
    framework.toControlledSymmetryFalsificationContext
      |>.SelectedControlledSymmetrySemanticsAt
        framework.controlledSymmetryFalsificationModel :=
  rfl

/--
The source derivation retains delayed stopped-muon detection, precession,
the stopped-pion null control with its limited scope, and the reflection
inference, but no shared explanation or terminal parity result.
-/
def glwParityFalsificationDerivationObtains
    (framework : GarwinExperimentFramework T) :
    GLWParityFalsificationDerivation -> Prop
  | .stoppedMuonPrecessionAsymmetry =>
      framework.StoppedMuonApparatusSetup /\
        framework.DelayedDetectionCalculation /\
          framework.PrecessionScanSetup /\
            framework.PrecessionScanCalculation /\
              framework.PolarizationInterpretationCalculation /\
                framework.StoppedPionControlSetup /\
                  framework.StoppedPionControlCalculation /\
                    framework.StoppedPionControlInterpretation /\
                      framework.StoppedPionControlScope /\
                        framework.ParityInferenceSetup /\
                          framework.ParityConservationPredictionCalculation /\
                            framework.ParityViolationInterpretationCalculation

/--
The stopped-muon experiment and reflected angular pair are selected before
the precession scan, null control, or parity-breaking output is consumed.
-/
theorem glw_inputs_realize_selected_controlled_symmetry_test_setup
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (setup : framework.ParityInferenceSetup) :
    framework.toControlledSymmetryFalsificationContext
      |>.SelectedPhysicalTestSetupAt
        framework.controlledSymmetryFalsificationModel := by
  rcases apparatus.1 with
    ⟨valid, _prepared, _formed, _stopped, _tagged, _gate, _gateWindow,
      _threshold, _thresholdValue⟩
  rcases setup with
    ⟨physical, transforms, _parityMap, initialAdmissible,
      transformedAdmissible⟩
  exact
    ⟨rfl, ⟨rfl, rfl, valid⟩, physical, transforms,
      initialAdmissible, transformedAdmissible⟩

/--
Physical Review 105 (1957), pp. 1415-1416: delayed stopped-muon detection,
the precession asymmetry, the stopped-pion null control, and the reflection
prediction construct the shared route without consuming the terminal parity
result.
-/
theorem glw_source_inputs_make_shared_controlled_symmetry_route_applicable
    (framework : GarwinExperimentFramework T)
    (apparatusSetup : framework.StoppedMuonApparatusSetup)
    (delayedDetection : framework.DelayedDetectionCalculation)
    (precessionSetup : framework.PrecessionScanSetup)
    (precessionCalculation : framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      framework.PolarizationInterpretationCalculation)
    (controlSetup : framework.StoppedPionControlSetup)
    (controlCalculation : framework.StoppedPionControlCalculation)
    (controlInterpretation : framework.StoppedPionControlInterpretation)
    (controlScope : framework.StoppedPionControlScope)
    (paritySetup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (parityInterpretation :
      framework.ParityViolationInterpretationCalculation) :
    framework.toControlledSymmetryFalsificationContext
      |>.RouteApplicableAt framework.controlledSymmetryFalsificationModel := by
  have apparatus :=
    framework.stopped_muon_coincidence_and_delayed_gate_establish_selected_record
      apparatusSetup delayedDetection
  have precession :=
    framework.polarization_preservation_and_precession_scan_establish_strong_muon_polarization
      apparatus precessionSetup precessionCalculation
        polarizationInterpretation
  have control :=
    framework.stopped_pion_null_scan_excludes_only_the_selected_field_alternative
      apparatus controlSetup controlCalculation controlInterpretation
        controlScope
  have parityResult :=
    framework.controlled_precession_asymmetry_refutes_parity_invariance
      precession control paritySetup prediction parityInterpretation
  have paradigmResult :=
    framework.parity_result_realizes_controlled_symmetry_falsification
      apparatus precession control paritySetup prediction parityResult
  exact
    framework.toControlledSymmetryFalsificationContext
      |>.setup_detection_and_calculations_make_route_applicable
        framework.controlled_symmetry_falsification_model_retains_glw_semantics
        (framework.glw_inputs_realize_selected_controlled_symmetry_test_setup
          apparatus paritySetup).2
        paradigmResult.1
        (fun _sharedSetup invariant => paradigmResult.2.1.2.2.2 invariant)
        (fun _detection => paradigmResult.2.2.1)

/--
The raw stopped-muon apparatus, precession, control, prediction, and
interpretation ordinarily explain the controlled parity failure without
retaining paper provenance or using either terminal result.
-/
theorem
    glw_source_inputs_realize_structural_controlled_symmetry_falsification
    (framework : GarwinExperimentFramework T)
    (apparatusSetup : framework.StoppedMuonApparatusSetup)
    (delayedDetection : framework.DelayedDetectionCalculation)
    (precessionSetup : framework.PrecessionScanSetup)
    (precessionCalculation : framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      framework.PolarizationInterpretationCalculation)
    (controlSetup : framework.StoppedPionControlSetup)
    (controlCalculation : framework.StoppedPionControlCalculation)
    (controlInterpretation : framework.StoppedPionControlInterpretation)
    (controlScope : framework.StoppedPionControlScope)
    (paritySetup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (parityInterpretation :
      framework.ParityViolationInterpretationCalculation) :
    framework.toControlledSymmetryFalsificationContext
      |>.DirectStructuralControlledSymmetryFalsificationExplanationAt
        framework.controlledSymmetryFalsificationModel := by
  exact
    framework.toControlledSymmetryFalsificationContext
      |>.applicable_route_realizes_structural_controlled_symmetry_falsification
        framework.controlledSymmetryFalsificationModel
        (framework.glw_source_inputs_make_shared_controlled_symmetry_route_applicable
          apparatusSetup delayedDetection precessionSetup precessionCalculation
            polarizationInterpretation controlSetup controlCalculation
              controlInterpretation controlScope paritySetup prediction
                parityInterpretation)

/--
The original stopped-muon source route source-sensitively explains the
controlled parity failure without using either terminal result.
-/
theorem
    glw_source_inputs_realize_source_structural_controlled_symmetry_falsification
    (framework : GarwinExperimentFramework T)
    (apparatusSetup : framework.StoppedMuonApparatusSetup)
    (delayedDetection : framework.DelayedDetectionCalculation)
    (precessionSetup : framework.PrecessionScanSetup)
    (precessionCalculation : framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      framework.PolarizationInterpretationCalculation)
    (controlSetup : framework.StoppedPionControlSetup)
    (controlCalculation : framework.StoppedPionControlCalculation)
    (controlInterpretation : framework.StoppedPionControlInterpretation)
    (controlScope : framework.StoppedPionControlScope)
    (paritySetup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (parityInterpretation :
      framework.ParityViolationInterpretationCalculation) :
    framework.toControlledSymmetryFalsificationContext
      |>.DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
        framework.controlledSymmetryFalsificationModel
        .stoppedMuonPrecessionAsymmetry
        framework.glwParityFalsificationDerivationObtains := by
  exact
    framework.toControlledSymmetryFalsificationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_controlled_symmetry_falsification
        framework.controlledSymmetryFalsificationModel
        GLWParityFalsificationDerivation.stoppedMuonPrecessionAsymmetry
        framework.glwParityFalsificationDerivationObtains
        ⟨apparatusSetup, delayedDetection, precessionSetup,
          precessionCalculation, polarizationInterpretation, controlSetup,
          controlCalculation, controlInterpretation, controlScope, paritySetup,
          prediction, parityInterpretation⟩
        (framework.glw_source_inputs_make_shared_controlled_symmetry_route_applicable
          apparatusSetup delayedDetection precessionSetup precessionCalculation
            polarizationInterpretation controlSetup controlCalculation
              controlInterpretation controlScope paritySetup prediction
                parityInterpretation)

/-
Primary source: Physical Review 105 (1957), pp. 1415-1417. The stopped-muon
precession scan and stopped-pion null control establish the angular
asymmetry, while space reflection relates the selected forward and reflected
configurations and parity invariance would equate their count rates.
-/
theorem glw_route_realizes_shared_controlled_symmetry_falsification
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult)
    (setup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.ParityViolationResult) :
    framework.toControlledSymmetryFalsificationContext
      |>.EstablishedControlledSymmetryFalsificationAt
        framework.controlledSymmetryFalsificationModel := by
  have paradigmResult :=
    framework.parity_result_realizes_controlled_symmetry_falsification
      apparatus precession control setup prediction result
  apply
    framework.toControlledSymmetryFalsificationContext
      |>.applicable_route_establishes_controlled_symmetry_falsification
  apply
    framework.toControlledSymmetryFalsificationContext
      |>.setup_detection_and_calculations_make_route_applicable
  · exact framework.controlled_symmetry_falsification_model_retains_glw_semantics
  · exact
      (framework.glw_inputs_realize_selected_controlled_symmetry_test_setup
        apparatus setup).2
  · exact paradigmResult.1
  · intro _sharedSetup invariant
    exact paradigmResult.2.1.2.2.2 invariant
  · intro _detection
    exact paradigmResult.2.2.1

theorem glw_route_exhibits_nonvacuous_controlled_symmetry_falsification
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult)
    (setup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.ParityViolationResult) :
    framework.controlledSymmetryFalsificationModel
      |>.NonvacuousControlledSymmetryFalsificationAt :=
  framework.toControlledSymmetryFalsificationContext
    |>.established_falsification_exhibits_nonvacuous_symmetry_breaking
      (framework.glw_route_realizes_shared_controlled_symmetry_falsification
        apparatus precession control setup prediction result)

def toControlledSymmetryFalsificationInterpretation
    (framework : GarwinExperimentFramework T) :
    ControlledSymmetryFalsificationInterpretation
      GLWTheory GLWWorld T.Experiment T.Record GLWExperimentalControl T.Record
        T.Value GLWControlResult GLWArtifactAlternative T.Decay
          T.Transformation T.Law T.AngularConfiguration T.Distribution
            T.CountRate T.Regime where
  theoryUsesFalsificationModel := fun theory model =>
    theory = .weakMesonDecay /\
      model = framework.controlledSymmetryFalsificationModel /\
        framework.modelOfTheory .stoppedMuonPrecessionExperiment theory
  falsificationModelRepresentsWorld := fun model world =>
    world = .selectedPionMuonDecayChain /\
      model = framework.controlledSymmetryFalsificationModel /\
        framework.modelRepresentsWorld
          .stoppedMuonPrecessionExperiment world framework.experimentalRegime
  theoryClaim := fun _ model claim =>
    framework.toControlledSymmetryFalsificationContext
      |>.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toControlledSymmetryFalsificationContext
      |>.ClaimHoldsAt model claim

theorem glw_controlled_symmetry_model_inputs_establish_grounding
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (setup : framework.ParityInferenceSetup)
    (theoryUse :
      framework.modelOfTheory .stoppedMuonPrecessionExperiment
        .weakMesonDecay)
    (worldRepresentation :
      framework.modelRepresentsWorld .stoppedMuonPrecessionExperiment
        .selectedPionMuonDecayChain framework.experimentalRegime) :
    framework.toControlledSymmetryFalsificationContext
      |>.TheoryModelGroundingAt
        framework.toControlledSymmetryFalsificationInterpretation
          .weakMesonDecay .selectedPionMuonDecayChain
            framework.controlledSymmetryFalsificationModel := by
  apply
    framework.toControlledSymmetryFalsificationContext
      |>.theory_model_inputs_establish_grounding
        framework.toControlledSymmetryFalsificationInterpretation
  · exact
      framework.glw_inputs_realize_selected_controlled_symmetry_test_setup
        apparatus setup
  · exact ⟨rfl, rfl, theoryUse⟩
  · exact ⟨rfl, rfl, worldRepresentation⟩
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem glw_route_establishes_grounded_shared_controlled_symmetry_falsification
    (framework : GarwinExperimentFramework T)
    (apparatus : framework.StoppedMuonApparatusResult)
    (precession : framework.PrecessionScanResult)
    (control : framework.StoppedPionControlResult)
    (setup : framework.ParityInferenceSetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.ParityViolationResult)
    (theoryUse :
      framework.modelOfTheory .stoppedMuonPrecessionExperiment
        .weakMesonDecay)
    (worldRepresentation :
      framework.modelRepresentsWorld .stoppedMuonPrecessionExperiment
        .selectedPionMuonDecayChain framework.experimentalRegime) :
    framework.toControlledSymmetryFalsificationContext
      |>.TheoryModelGroundedControlledSymmetryFalsificationAt
        framework.toControlledSymmetryFalsificationInterpretation
          .weakMesonDecay .selectedPionMuonDecayChain
            framework.controlledSymmetryFalsificationModel :=
  framework.toControlledSymmetryFalsificationContext
    |>.established_falsification_and_grounding_establish_grounded_result
      (framework.glw_route_realizes_shared_controlled_symmetry_falsification
        apparatus precession control setup prediction result)
      (framework.glw_controlled_symmetry_model_inputs_establish_grounding
        apparatus setup theoryUse worldRepresentation)

theorem grounded_glw_falsification_transfers_every_shared_claim
    (framework : GarwinExperimentFramework T)
    (grounded :
      framework.toControlledSymmetryFalsificationContext
        |>.TheoryModelGroundedControlledSymmetryFalsificationAt
          framework.toControlledSymmetryFalsificationInterpretation
            GLWTheory.weakMesonDecay GLWWorld.selectedPionMuonDecayChain
              framework.controlledSymmetryFalsificationModel) :
    forall claim,
      (framework.toControlledSymmetryFalsificationContext
        |>.toTheoryModelContext
          framework.toControlledSymmetryFalsificationInterpretation
        |>.theoryEntails
          (ControlledSymmetryFalsificationContext.theoryAt
            GLWTheory.weakMesonDecay
              framework.controlledSymmetryFalsificationModel)
          claim ()) /\
        (framework.toControlledSymmetryFalsificationContext
          |>.toTheoryModelContext
            framework.toControlledSymmetryFalsificationInterpretation
          |>.trueIn
            (ControlledSymmetryFalsificationContext.worldAt
              GLWWorld.selectedPionMuonDecayChain
                framework.controlledSymmetryFalsificationModel)
            claim ()) :=
  framework.toControlledSymmetryFalsificationContext
    |>.grounded_falsification_transfers_every_shared_claim grounded

def toEstablishmentStatusContext
    (framework : GarwinExperimentFramework T) :
    EstablishmentStatusContext GLWStatusClaim T.Regime where
  establishedAt := fun claim regime =>
    match claim with
    | .parityViolation =>
        framework.selectedDecayParityViolatedAt
          framework.positiveMuonDecay regime
    | .chargeConjugationViolation =>
        framework.chargeConjugationViolatedAt
          framework.positiveMuonDecay regime
    | .timeReversalViolation =>
        framework.timeReversalViolationEstablishedAt
          framework.positiveMuonDecay regime
    | .exactGTwo =>
        framework.exactGTwoEstablishedAt framework.positiveMuonMoment regime
    | .spinOneHalf =>
        framework.spinOneHalfEstablishedAt framework.positiveMuon regime
    | .uniqueTwoComponentModel => framework.modelUniquelyConfirmedAt regime
    | .precisionExperimentCompleted =>
        framework.precisionMagneticResonanceExperimentPerformedAt regime

theorem complete_result_preserves_established_and_nonestablished_statuses
    (framework : GarwinExperimentFramework T)
    (complete : framework.CompletePaperResult) :
    framework.toEstablishmentStatusContext.establishedAt
        .parityViolation framework.experimentalRegime ∧
      framework.toEstablishmentStatusContext.establishedAt
        .chargeConjugationViolation framework.experimentalRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .timeReversalViolation framework.experimentalRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .exactGTwo framework.experimentalRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .spinOneHalf framework.experimentalRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .uniqueTwoComponentModel framework.highEnergyRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .precisionExperimentCompleted framework.experimentalRegime := by
  rcases complete with
    ⟨_proposal, _apparatus, _precession, _control, _causalInfluence,
      parity, charge, _fit, moment, rotation, model, _extensions⟩
  rcases moment with
    ⟨_momentSetup, _extracted, _approximateG, _gUncertainty, _fieldAccuracy,
      _uncertaintySource, _frequencyMatch, _independentEvidence,
      _transitAccuracy, notExactG, _proposedPrecision, precisionNotPerformed⟩
  rcases rotation with
    ⟨_rotationSetup, _shiftAngle, _matchedShift, _periodic, _sign,
      _probableSpin, spinNotEstablished⟩
  rcases model with
    ⟨_modelSetup, _predicted, _predictedValue, _observed, _observedValue,
      _observedUncertainty, _agreement, _energyDependence, _proofNoteValues,
      _roughAgreement, _notExactAgreement, notUnique⟩
  exact
    ⟨parity.2.2, charge.2.2.1, charge.2.2.2.2, notExactG,
      spinNotEstablished, notUnique, precisionNotPerformed⟩

/-! ## Theory/model/world grounding -/

def claimSemantics
    (framework : GarwinExperimentFramework T) : GLWClaim -> Prop
  | .decayProposal => framework.DecayProposalResult
  | .apparatusReady => framework.StoppedMuonApparatusResult
  | .polarizedAsymmetry => framework.PrecessionScanResult
  | .selectedArtifactExcluded => framework.StoppedPionControlResult
  | .performedCausalInfluence =>
      framework.PerformedPrecessionInfluenceResult
  | .parityViolated => framework.ParityViolationResult
  | .chargeConjugationViolated => framework.ChargeConjugationResult
  | .angularFitScoped => framework.AngularFitResult
  | .finiteAccuracyMoment => framework.MagneticMomentResult
  | .qualifiedSpinAssessment => framework.RotationAndSpinResult
  | .approximateModelComparison => framework.ModelComparisonResult
  | .materialExtensions => framework.ExtensionResult
  | .prospectivePrecision =>
      framework.precisionMagneticResonanceExperimentProposedAt
          framework.experimentalRegime ∧
        ¬framework.precisionMagneticResonanceExperimentPerformedAt
          framework.experimentalRegime

def AllModelClaims (framework : GarwinExperimentFramework T) : Prop :=
  ∀ claim, framework.claimSemantics claim

theorem complete_result_realizes_every_model_claim
    (framework : GarwinExperimentFramework T)
    (complete : framework.CompletePaperResult) :
    framework.AllModelClaims := by
  rcases complete with
    ⟨proposal, apparatus, precession, control, causalInfluence, parity,
      charge, fit, moment, rotation, model, extensions⟩
  intro claim
  cases claim with
  | decayProposal => exact proposal
  | apparatusReady => exact apparatus
  | polarizedAsymmetry => exact precession
  | selectedArtifactExcluded => exact control
  | performedCausalInfluence => exact causalInfluence
  | parityViolated => exact parity
  | chargeConjugationViolated => exact charge
  | angularFitScoped => exact fit
  | finiteAccuracyMoment => exact moment
  | qualifiedSpinAssessment => exact rotation
  | approximateModelComparison => exact model
  | materialExtensions => exact extensions
  | prospectivePrecision =>
      rcases moment with
        ⟨_momentSetup, _extracted, _approximateG, _gUncertainty,
          _fieldAccuracy, _uncertaintySource, _frequencyMatch,
          _independentEvidence, _transitAccuracy, _notExactG, proposed,
          notPerformed⟩
      exact ⟨proposed, notPerformed⟩

def toTheoryModelContext (framework : GarwinExperimentFramework T) :
    TheoryModelContext GLWWorld GLWTheory GLWModel GLWClaim T.Regime where
  modelOf := framework.modelOfTheory
  represents := framework.modelRepresentsWorld
  modelEntails := framework.modelClaim
  theoryEntails := framework.theoryClaim
  trueIn := framework.physicalClaim

def ClaimAppliesAt
    (framework : GarwinExperimentFramework T)
    (claim : GLWClaim) (regime : T.Regime) : Prop :=
  match claim with
  | .approximateModelComparison => regime = framework.highEnergyRegime
  | .materialExtensions =>
      regime = framework.negativeMuonRegime ∨
        regime = framework.materialComparisonRegime
  | _ => regime = framework.experimentalRegime

def ModelClaimBridges (framework : GarwinExperimentFramework T) : Prop :=
  ∀ claim regime,
    framework.ClaimAppliesAt claim regime ->
      framework.claimSemantics claim ->
      framework.modelClaim
        .stoppedMuonPrecessionExperiment claim regime

theorem complete_result_establishes_all_model_claims_through_bridges
    (framework : GarwinExperimentFramework T)
    (complete : framework.CompletePaperResult)
    (bridges : framework.ModelClaimBridges) :
    ∀ claim regime,
      framework.ClaimAppliesAt claim regime ->
      framework.modelClaim
        .stoppedMuonPrecessionExperiment claim regime :=
  fun claim regime applies =>
    bridges claim regime applies
      (framework.complete_result_realizes_every_model_claim complete claim)

def TheoryModelGrounding (framework : GarwinExperimentFramework T) : Prop :=
  ∀ regime,
    (∃ claim, framework.ClaimAppliesAt claim regime) ->
      framework.toTheoryModelContext.ModelConclusionsTransferToTheory
          .stoppedMuonPrecessionExperiment .weakMesonDecay regime ∧
        framework.toTheoryModelContext.ModelConclusionsAreWorldSound
          .stoppedMuonPrecessionExperiment .selectedPionMuonDecayChain regime

def GroundedCompleteAssessment
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.CompletePaperResult ∧
    framework.AllModelClaims ∧
      framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_assessment
    (framework : GarwinExperimentFramework T)
    (complete : framework.CompletePaperResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteAssessment :=
  ⟨complete, framework.complete_result_realizes_every_model_claim complete,
    grounding⟩

theorem grounded_assessment_transfers_each_bridged_claim_to_theory_and_world
    (framework : GarwinExperimentFramework T)
    (grounded : framework.GroundedCompleteAssessment)
    (bridges : framework.ModelClaimBridges) (claim : GLWClaim)
    (regime : T.Regime) (applies : framework.ClaimAppliesAt claim regime) :
    framework.theoryClaim
        .weakMesonDecay claim regime ∧
      framework.physicalClaim
        .selectedPionMuonDecayChain claim regime := by
  rcases grounded with ⟨complete, _allClaims, grounding⟩
  rcases grounding regime ⟨claim, applies⟩ with
    ⟨theoryGrounding, worldGrounding⟩
  have modelClaim :=
    bridges claim regime applies
      (framework.complete_result_realizes_every_model_claim complete claim)
  exact
    ⟨theoryGrounding.2 claim modelClaim,
      worldGrounding.2 claim modelClaim⟩

/-! ## Countermodels for invalid strengthenings -/

namespace Countermodels

structure ReducedProposalReadout where
  proposedDecayTests : Nat
  performedExposureMinutes : Real
  observedDecayEvents : Nat

def WeakSymmetryTestWasProposed
    (readout : ReducedProposalReadout) : Prop :=
  0 < readout.proposedDecayTests

def WeakSymmetryTestWasObserved
    (readout : ReducedProposalReadout) : Prop :=
  0 < readout.performedExposureMinutes ∧
    0 < readout.observedDecayEvents

def proposalWithoutExposure : ReducedProposalReadout where
  proposedDecayTests := 1
  performedExposureMinutes := 0
  observedDecayEvents := 0

theorem a_weak_symmetry_proposal_does_not_supply_an_observation :
    WeakSymmetryTestWasProposed proposalWithoutExposure ∧
      ¬WeakSymmetryTestWasObserved proposalWithoutExposure := by
  norm_num [WeakSymmetryTestWasProposed, WeakSymmetryTestWasObserved,
    proposalWithoutExposure]

structure ReducedPrecessionReadout where
  positiveCurrent : Real
  negativeCurrent : Real
  positiveCurrentRate : Real
  negativeCurrentRate : Real
  fieldPerAmpere : Real
  gateDelayMicroseconds : Real
  gateDurationMicroseconds : Real
  phaseCalibrationResidual : Real
  decayPolarizationFraction : Real

def CurrentDependentCountObserved
    (readout : ReducedPrecessionReadout) : Prop :=
  readout.positiveCurrent ≠ readout.negativeCurrent ∧
    0 < readout.positiveCurrentRate ∧ 0 < readout.negativeCurrentRate ∧
      readout.positiveCurrentRate ≠ readout.negativeCurrentRate

def PrecessionBridgeEstablishesPolarization
    (readout : ReducedPrecessionReadout) : Prop :=
  0 < readout.fieldPerAmpere ∧ 0 < readout.gateDelayMicroseconds ∧
    0 < readout.gateDurationMicroseconds ∧
      readout.phaseCalibrationResidual = 0 ∧
        0 < readout.decayPolarizationFraction

noncomputable def currentDependentButUncalibrated :
    ReducedPrecessionReadout where
  positiveCurrent := 17 / 100
  negativeCurrent := -15 / 100
  positiveCurrentRate := 6 / 5
  negativeCurrentRate := 4 / 5
  fieldPerAmpere := 79
  gateDelayMicroseconds := 3 / 4
  gateDurationMicroseconds := 5 / 4
  phaseCalibrationResidual := 1
  decayPolarizationFraction := 0

theorem a_current_dependent_count_without_the_precession_bridge_does_not_establish_polarization :
    CurrentDependentCountObserved currentDependentButUncalibrated ∧
      ¬PrecessionBridgeEstablishesPolarization
        currentDependentButUncalibrated := by
  norm_num [CurrentDependentCountObserved,
    PrecessionBridgeEstablishesPolarization,
    currentDependentButUncalibrated]

structure ReducedStoppedPionControlReadout where
  currentRateRatio : Real
  ratioUncertainty : Real
  selectedFieldEffect : Real
  detectorDrift : Real

def StoppedPionControlIsNull
    (readout : ReducedStoppedPionControlReadout) : Prop :=
  0 < readout.ratioUncertainty ∧
    |readout.currentRateRatio - 1| <= readout.ratioUncertainty ∧
      readout.selectedFieldEffect = 0

def EveryArtifactIsExcluded
    (readout : ReducedStoppedPionControlReadout) : Prop :=
  readout.detectorDrift = 0

noncomputable def nullStoppedPionWithDetectorDrift :
    ReducedStoppedPionControlReadout where
  currentRateRatio := 989 / 1000
  ratioUncertainty := 28 / 1000
  selectedFieldEffect := 0
  detectorDrift := 1 / 100

theorem one_null_control_does_not_exclude_every_artifact :
    StoppedPionControlIsNull nullStoppedPionWithDetectorDrift ∧
      ¬EveryArtifactIsExcluded nullStoppedPionWithDetectorDrift := by
  norm_num [StoppedPionControlIsNull, EveryArtifactIsExcluded,
    nullStoppedPionWithDetectorDrift, abs_of_nonpos]

structure ReducedDiscreteSymmetryReadout where
  parityForwardRate : Real
  parityReflectedRate : Real
  chargeForwardRate : Real
  chargeConjugateRate : Real
  timeForwardRate : Real
  timeReversedRate : Real

def ParityViolationObserved
    (readout : ReducedDiscreteSymmetryReadout) : Prop :=
  0 < readout.parityForwardRate ∧ 0 < readout.parityReflectedRate ∧
    readout.parityForwardRate ≠ readout.parityReflectedRate

def ChargeConjugationViolationObserved
    (readout : ReducedDiscreteSymmetryReadout) : Prop :=
  readout.chargeForwardRate ≠ readout.chargeConjugateRate

def TimeReversalViolationObserved
    (readout : ReducedDiscreteSymmetryReadout) : Prop :=
  readout.timeForwardRate ≠ readout.timeReversedRate

def parityOnlyReadout : ReducedDiscreteSymmetryReadout where
  parityForwardRate := 2
  parityReflectedRate := 1
  chargeForwardRate := 1
  chargeConjugateRate := 1
  timeForwardRate := 1
  timeReversedRate := 1

theorem parity_failure_alone_decides_neither_charge_conjugation_nor_time_reversal :
    ParityViolationObserved parityOnlyReadout ∧
      ¬ChargeConjugationViolationObserved parityOnlyReadout ∧
        ¬TimeReversalViolationObserved parityOnlyReadout := by
  norm_num [ParityViolationObserved, ChargeConjugationViolationObserved,
    TimeReversalViolationObserved, parityOnlyReadout]

def parityAndChargeReadout : ReducedDiscreteSymmetryReadout where
  parityForwardRate := 2
  parityReflectedRate := 1
  chargeForwardRate := 2
  chargeConjugateRate := 1
  timeForwardRate := 1
  timeReversedRate := 1

theorem parity_and_charge_conjugation_failure_do_not_supply_a_time_reversal_conclusion :
    ParityViolationObserved parityAndChargeReadout ∧
      ChargeConjugationViolationObserved parityAndChargeReadout ∧
        ¬TimeReversalViolationObserved parityAndChargeReadout := by
  norm_num [ParityViolationObserved, ChargeConjugationViolationObserved,
    TimeReversalViolationObserved, parityAndChargeReadout]

structure ReducedCoefficientBoundReadout where
  observedMagnitude : Real
  firstPolarizationFraction : Real
  firstIntrinsicCoefficient : Real
  secondPolarizationFraction : Real
  secondIntrinsicCoefficient : Real

def SameObservedLowerBound
    (readout : ReducedCoefficientBoundReadout) : Prop :=
  0 < readout.observedMagnitude ∧
    0 < readout.firstPolarizationFraction ∧
      readout.firstPolarizationFraction <= 1 ∧
        0 < readout.secondPolarizationFraction ∧
          readout.secondPolarizationFraction <= 1 ∧
            readout.observedMagnitude =
                readout.firstPolarizationFraction *
                  |readout.firstIntrinsicCoefficient| ∧
              readout.observedMagnitude =
                readout.secondPolarizationFraction *
                  |readout.secondIntrinsicCoefficient|

def IntrinsicCoefficientIsDetermined
    (readout : ReducedCoefficientBoundReadout) : Prop :=
  readout.firstIntrinsicCoefficient = readout.secondIntrinsicCoefficient

noncomputable def twoPolarizationCompatibleCoefficients :
    ReducedCoefficientBoundReadout where
  observedMagnitude := 1 / 3
  firstPolarizationFraction := 1
  firstIntrinsicCoefficient := -1 / 3
  secondPolarizationFraction := 1 / 2
  secondIntrinsicCoefficient := -2 / 3

theorem a_coefficient_lower_bound_does_not_determine_the_intrinsic_coefficient :
    SameObservedLowerBound twoPolarizationCompatibleCoefficients ∧
      ¬IntrinsicCoefficientIsDetermined
        twoPolarizationCompatibleCoefficients := by
  norm_num [SameObservedLowerBound, IntrinsicCoefficientIsDetermined,
    twoPolarizationCompatibleCoefficients, abs_of_nonpos]

structure ReducedAngularDistributionReadout where
  normalization : Real
  coefficient : Real
  angle : Real
  observedRate : Real

def NontrivialAngularMeasurement
    (readout : ReducedAngularDistributionReadout) : Prop :=
  0 < readout.normalization ∧ readout.coefficient ≠ 0 ∧
    0 < readout.observedRate

def PrintedAngularDistributionFormula
    (readout : ReducedAngularDistributionReadout) : Prop :=
  readout.observedRate = readout.normalization *
    (1 + readout.coefficient * Real.cos readout.angle)

noncomputable def wrongCosineDistributionReadout :
    ReducedAngularDistributionReadout where
  normalization := 3
  coefficient := -1 / 3
  angle := 0
  observedRate := 3

theorem a_named_angular_distribution_does_not_supply_the_printed_cosine_formula :
    NontrivialAngularMeasurement wrongCosineDistributionReadout ∧
      ¬PrintedAngularDistributionFormula
        wrongCosineDistributionReadout := by
  norm_num [NontrivialAngularMeasurement,
    PrintedAngularDistributionFormula, wrongCosineDistributionReadout]
  exact (by norm_num : (3 : Real) ≠ 2)

def finiteAccuracyG (g : Real) : Prop :=
  |g - 2| <= 1 / 10

theorem finite_accuracy_g_two_does_not_supply_exact_equality :
    finiteAccuracyG (21 / 10) ∧ (21 / 10 : Real) ≠ 2 := by
  norm_num [finiteAccuracyG, abs_of_nonneg]

structure ReducedRotationReadout where
  detectorRotationDegrees : Real
  inferredPrecessionDegrees : Real
  rotationToleranceDegrees : Real
  periodTurns : Real
  magneticMomentSign : Int
  selectedSpinTwice : Nat

def RotationPeriodAndMomentSignAgree
    (readout : ReducedRotationReadout) : Prop :=
  0 < readout.rotationToleranceDegrees ∧
    |readout.inferredPrecessionDegrees - readout.detectorRotationDegrees| <=
      readout.rotationToleranceDegrees ∧
        readout.periodTurns = 1 ∧ readout.magneticMomentSign = 1

def ExactSpinOneHalfAssignment
    (readout : ReducedRotationReadout) : Prop :=
  readout.selectedSpinTwice = 1

def rotationWithoutSpinAssignment : ReducedRotationReadout where
  detectorRotationDegrees := 35
  inferredPrecessionDegrees := 37
  rotationToleranceDegrees := 3
  periodTurns := 1
  magneticMomentSign := 1
  selectedSpinTwice := 3

theorem detector_rotation_does_not_by_itself_establish_particle_spin :
    RotationPeriodAndMomentSignAgree rotationWithoutSpinAssignment ∧
      ¬ExactSpinOneHalfAssignment rotationWithoutSpinAssignment := by
  norm_num [RotationPeriodAndMomentSignAgree, ExactSpinOneHalfAssignment,
    rotationWithoutSpinAssignment, abs_of_nonneg]
  exact (by norm_num : |(2 : Real)| <= 3)

structure ReducedRatioComparisonReadout where
  observedPeakToValleyRatio : Real
  comparisonTolerance : Real
  firstModelPrediction : Real
  secondModelPrediction : Real

def RoughRatioAgreement
    (readout : ReducedRatioComparisonReadout) : Prop :=
  0 < readout.comparisonTolerance ∧
    |readout.observedPeakToValleyRatio - readout.firstModelPrediction| <=
      readout.comparisonTolerance

def UniqueModelConfirmation
    (readout : ReducedRatioComparisonReadout) : Prop :=
  |readout.observedPeakToValleyRatio - readout.secondModelPrediction| <=
      readout.comparisonTolerance ->
    readout.firstModelPrediction = readout.secondModelPrediction

noncomputable def twoModelsWithinRoughTolerance :
    ReducedRatioComparisonReadout where
  observedPeakToValleyRatio := 192 / 100
  comparisonTolerance := 3 / 5
  firstModelPrediction := 5 / 2
  secondModelPrediction := 2

theorem rough_ratio_agreement_does_not_uniquely_confirm_the_model :
    RoughRatioAgreement twoModelsWithinRoughTolerance ∧
      ¬UniqueModelConfirmation twoModelsWithinRoughTolerance := by
  norm_num [RoughRatioAgreement, UniqueModelConfirmation,
    twoModelsWithinRoughTolerance, abs_of_nonpos]

structure ReducedMaterialReadout where
  carbonRatio : Real
  polyethyleneRatio : Real
  calciumRatio : Real
  emulsionRatio : Real
  targetTolerance : Real

def SeveralMaterialResultsAgree
    (readout : ReducedMaterialReadout) : Prop :=
  0 < readout.carbonRatio ∧ 0 < readout.polyethyleneRatio ∧
    0 < readout.calciumRatio ∧ 0 < readout.targetTolerance ∧
      |readout.polyethyleneRatio - readout.carbonRatio| <=
          readout.targetTolerance ∧
        |readout.calciumRatio - readout.carbonRatio| <=
          readout.targetTolerance

def TargetIndependentAsymmetry
    (readout : ReducedMaterialReadout) : Prop :=
  |readout.emulsionRatio - readout.carbonRatio| <= readout.targetTolerance

noncomputable def selectedTargetsWithWeakerEmulsion :
    ReducedMaterialReadout where
  carbonRatio := 186 / 100
  polyethyleneRatio := 186 / 100
  calciumRatio := 186 / 100
  emulsionRatio := 140 / 100
  targetTolerance := 1 / 10

theorem several_material_results_do_not_establish_target_independence :
    SeveralMaterialResultsAgree selectedTargetsWithWeakerEmulsion ∧
      ¬TargetIndependentAsymmetry selectedTargetsWithWeakerEmulsion := by
  norm_num [SeveralMaterialResultsAgree, TargetIndependentAsymmetry,
    selectedTargetsWithWeakerEmulsion, abs_of_nonpos]
  exact (by norm_num : (0 : Real) <= 1 / 10)

structure ReducedPrecisionExperimentReadout where
  requestedRelativeAccuracy : Real
  plannedExposureMinutes : Real
  performedExposureMinutes : Real
  precisionEventCount : Nat

def PrecisionExperimentWasProposed
    (readout : ReducedPrecisionExperimentReadout) : Prop :=
  0 < readout.requestedRelativeAccuracy ∧ 0 < readout.plannedExposureMinutes

def PrecisionExperimentWasPerformed
    (readout : ReducedPrecisionExperimentReadout) : Prop :=
  0 < readout.performedExposureMinutes ∧ 0 < readout.precisionEventCount

noncomputable def precisionPlanWithoutRun :
    ReducedPrecisionExperimentReadout where
  requestedRelativeAccuracy := 1 / 100
  plannedExposureMinutes := 60
  performedExposureMinutes := 0
  precisionEventCount := 0

theorem a_proposed_precision_experiment_is_not_a_performed_experiment :
    PrecisionExperimentWasProposed precisionPlanWithoutRun ∧
      ¬PrecisionExperimentWasPerformed precisionPlanWithoutRun := by
  norm_num [PrecisionExperimentWasProposed,
    PrecisionExperimentWasPerformed, precisionPlanWithoutRun]

structure ReducedExperimentalGroundingReadout where
  modelForwardRate : Real
  modelReflectedRate : Real
  measuredForwardRate : Real
  measuredReflectedRate : Real
  representationResidual : Real

def ModelPredictsAsymmetry
    (readout : ReducedExperimentalGroundingReadout) : Prop :=
  0 < readout.modelForwardRate ∧ 0 < readout.modelReflectedRate ∧
    readout.modelForwardRate ≠ readout.modelReflectedRate

def TheoryTransfersModelPrediction
    (readout : ReducedExperimentalGroundingReadout) : Prop :=
  readout.representationResidual = 0 ∧
    readout.modelForwardRate = readout.measuredForwardRate ∧
      readout.modelReflectedRate = readout.measuredReflectedRate

def ExperimentalAsymmetryIsTrue
    (readout : ReducedExperimentalGroundingReadout) : Prop :=
  readout.measuredForwardRate ≠ readout.measuredReflectedRate

def technicalConclusionWithoutGrounding :
    ReducedExperimentalGroundingReadout where
  modelForwardRate := 2
  modelReflectedRate := 1
  measuredForwardRate := 1
  measuredReflectedRate := 1
  representationResidual := 1

theorem a_model_level_conclusion_does_not_transfer_without_grounding :
    ModelPredictsAsymmetry technicalConclusionWithoutGrounding ∧
      ¬TheoryTransfersModelPrediction technicalConclusionWithoutGrounding ∧
        ¬ExperimentalAsymmetryIsTrue technicalConclusionWithoutGrounding := by
  norm_num [ModelPredictsAsymmetry, TheoryTransfersModelPrediction,
    ExperimentalAsymmetryIsTrue, technicalConclusionWithoutGrounding]

end Countermodels

end GarwinExperimentFramework

end PhysicsLogic.Papers.GarwinLedermanWeinrich1957
