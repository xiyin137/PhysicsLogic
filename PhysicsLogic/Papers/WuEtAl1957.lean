import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import PhysicsLogic.Framework.ControlledSymmetryFalsification
import PhysicsLogic.Paradigm.ExperimentalInference
import PhysicsLogic.Paradigm.ExperimentalSymmetryInference
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.Symmetry
import PhysicsLogic.Philosophy.TheoryModel

/-!
# Formal Logic of Wu et al. 1957

This module parses C. S. Wu, E. Ambler, R. W. Hayward, D. D. Hoppes, and
R. P. Hudson's *Experimental Test of Parity Conservation in Beta Decay*.
It separates preparation and gamma calibration, beta-asymmetry observation,
artifact controls, the physical parity inference, rough parameter estimates,
and the conditional charge-conjugation and deferred time-reversal claims.

The detector response, nuclear-polarization analysis, backscattering
correction, coupling comparison, and other physics calculations remain
explicit theorem parameters. Lean checks their logical use and preserves the
paper's quantitative and experimental qualifications.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WuEtAl1957

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.ExperimentalInference
open PhysicsLogic.Paradigm.ExperimentalSymmetryInference
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Philosophy.Symmetry
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Framework

universe
  uDescription uSample uSampleState uPreparation uIntervention uProcedure
  uApparatus uQuantity uValue uRecord uDecay uInteraction uLaw
  uTransformation uAngularConfiguration uDistribution uCountRate
  uSpinOrientation uMomentumDirection uFieldDirection uControlSpecimen
  uCoefficient uRatio uCorrectionSuite uRegime

inductive WuTheory where
  | weakBetaDecay
deriving DecidableEq

inductive WuModel where
  | orientedCobaltExperiment
deriving DecidableEq

inductive WuWorld where
  | selectedCobalt60Decay
deriving DecidableEq

/-- The paper-local polarized-cobalt parity-falsification derivation. -/
inductive WuParityFalsificationDerivation where
  | orientedCobaltBetaAsymmetry

inductive WuHypothesis where
  | parityConserving
  | parityViolating
deriving DecidableEq

inductive WuOutcome where
  | angularSymmetry
  | largeDirectionalAsymmetry
deriving DecidableEq

inductive WuExperimentalControl where
  | fieldReversal
  | unpolarizedDisk
  | rubbedSalt
deriving DecidableEq

inductive WuControlResult where
  | reversalStable
  | diskNull
  | saltNull
deriving DecidableEq

inductive WuArtifactAlternative where
  | remanentMagnetization
  | transverseFieldDistortion
  | internalElectronPathEffect
deriving DecidableEq

inductive WuStatusClaim where
  | parityViolation
  | exactAlpha
  | chargeConjugationViolation
  | timeReversalDecision
  | rigorousFollowupControls
deriving DecidableEq

inductive WuClaim where
  | selectedDecayAndTest
  | polarizationCalibrated
  | betaAsymmetryObserved
  | selectedArtifactsExcluded
  | parityViolated
  | alphaRoughlyBounded
  | betaRoughlyBounded
  | exactAlphaOpen
  | tensorCouplingSignsOpposite
  | chargeConjugationViolated
  | timeReversalOpen
  | followupControlsOpen
deriving DecidableEq

structure Wu1957Types where
  Description : Type uDescription
  Sample : Type uSample
  SampleState : Type uSampleState
  Preparation : Type uPreparation
  Intervention : Type uIntervention
  Procedure : Type uProcedure
  Apparatus : Type uApparatus
  Quantity : Type uQuantity
  Value : Type uValue
  Record : Type uRecord
  Decay : Type uDecay
  Interaction : Type uInteraction
  Law : Type uLaw
  Transformation : Type uTransformation
  AngularConfiguration : Type uAngularConfiguration
  Distribution : Type uDistribution
  CountRate : Type uCountRate
  SpinOrientation : Type uSpinOrientation
  MomentumDirection : Type uMomentumDirection
  FieldDirection : Type uFieldDirection
  ControlSpecimen : Type uControlSpecimen
  Coefficient : Type uCoefficient
  Ratio : Type uRatio
  CorrectionSuite : Type uCorrectionSuite
  Regime : Type uRegime

/-- The selected cold and warm count-rate comparisons printed in Fig. 2.
The graph supplies directional inequalities and a gamma-anisotropy quotient,
not exact cold-count values or a fully resolved polarization model. -/
structure FigureTwoCountReadout where
  coldEquatorialGammaRateValue : Real
  coldPolarGammaRateValue : Real
  warmEquatorialGammaRateValue : Real
  warmPolarGammaRateValue : Real
  coldGammaAnisotropyValue : Real
  warmGammaAnisotropyValue : Real
  warmBetaNormalizationValue : Real
  upwardFieldColdBetaRateValue : Real
  downwardFieldColdBetaRateValue : Real
  upwardFieldWarmBetaRateValue : Real
  downwardFieldWarmBetaRateValue : Real
  unpolarizedDiskAsymmetryValue : Real
  rubbedSaltAsymmetryValue : Real

namespace FigureTwoCountReadout

def GammaCountDomainAt (readout : FigureTwoCountReadout) : Prop :=
  0 < readout.coldEquatorialGammaRateValue ∧
    0 < readout.coldPolarGammaRateValue ∧
      0 < readout.warmEquatorialGammaRateValue ∧
        0 < readout.warmPolarGammaRateValue

/-- Physical Review p. 1414, Fig. 2: the gamma anisotropy is exactly
`[W(pi / 2) - W(0)] / W(pi / 2)`; its cold signal is positive and vanishes
when the sample warms. -/
def PrintedGammaAnisotropyFigureAt
    (readout : FigureTwoCountReadout) : Prop :=
  readout.GammaCountDomainAt ∧
    readout.coldGammaAnisotropyValue =
        (readout.coldEquatorialGammaRateValue -
            readout.coldPolarGammaRateValue) /
          readout.coldEquatorialGammaRateValue ∧
      0 < readout.coldGammaAnisotropyValue ∧
        readout.warmGammaAnisotropyValue =
            (readout.warmEquatorialGammaRateValue -
                readout.warmPolarGammaRateValue) /
              readout.warmEquatorialGammaRateValue ∧
          readout.warmGammaAnisotropyValue = 0

def BetaCountDomainAt (readout : FigureTwoCountReadout) : Prop :=
  0 < readout.warmBetaNormalizationValue ∧
    0 < readout.upwardFieldColdBetaRateValue ∧
      0 < readout.downwardFieldColdBetaRateValue ∧
        0 < readout.upwardFieldWarmBetaRateValue ∧
          0 < readout.downwardFieldWarmBetaRateValue

/-- The bottom panel of Fig. 2 places the upward-field cold branch below the
warm-normalized baseline and the downward-field cold branch above it; both
return to the same warm counting rate. -/
def PrintedBetaFieldReversalFigureAt
    (readout : FigureTwoCountReadout) : Prop :=
  readout.BetaCountDomainAt ∧
    readout.upwardFieldColdBetaRateValue /
          readout.warmBetaNormalizationValue < 1 ∧
      1 < readout.downwardFieldColdBetaRateValue /
          readout.warmBetaNormalizationValue ∧
        readout.upwardFieldWarmBetaRateValue =
            readout.warmBetaNormalizationValue ∧
          readout.downwardFieldWarmBetaRateValue =
            readout.warmBetaNormalizationValue

/-- The plastic-disk and rubbed-salt specimens independently show no beta
asymmetry; neither null result is inferred from the field-reversal graph. -/
def NullUnpolarizedControlReadoutsAt
    (readout : FigureTwoCountReadout) : Prop :=
  readout.unpolarizedDiskAsymmetryValue = 0 ∧
    readout.rubbedSaltAsymmetryValue = 0

theorem cold_gamma_anisotropy_requires_unequal_directional_count_rates
    (readout : FigureTwoCountReadout)
    (source : readout.PrintedGammaAnisotropyFigureAt) :
    readout.coldEquatorialGammaRateValue ≠
      readout.coldPolarGammaRateValue := by
  intro equalRates
  have quotient := source.2.1
  rw [equalRates, sub_self, zero_div] at quotient
  exact (lt_irrefl 0) (quotient ▸ source.2.2.1)

theorem field_reversal_branches_distinguish_cold_beta_count_rates
    (readout : FigureTwoCountReadout)
    (source : readout.PrintedBetaFieldReversalFigureAt) :
    readout.upwardFieldColdBetaRateValue ≠
      readout.downwardFieldColdBetaRateValue := by
  intro equalRates
  have upward := source.2.1
  have downward := source.2.2.1
  rw [equalRates] at upward
  exact (not_lt_of_ge (le_of_lt downward)) upward

namespace Countermodels

noncomputable def selectedFigureReadout : FigureTwoCountReadout where
  coldEquatorialGammaRateValue := 4
  coldPolarGammaRateValue := 3
  warmEquatorialGammaRateValue := 4
  warmPolarGammaRateValue := 4
  coldGammaAnisotropyValue := 1 / 4
  warmGammaAnisotropyValue := 0
  warmBetaNormalizationValue := 1
  upwardFieldColdBetaRateValue := 3 / 4
  downwardFieldColdBetaRateValue := 5 / 4
  upwardFieldWarmBetaRateValue := 1
  downwardFieldWarmBetaRateValue := 1
  unpolarizedDiskAsymmetryValue := 0
  rubbedSaltAsymmetryValue := 0

noncomputable def namedGammaSignalWithWrongQuotient :
    FigureTwoCountReadout :=
  { selectedFigureReadout with coldGammaAnisotropyValue := 1 / 2 }

def NamedPositiveGammaAnisotropyAt
    (readout : FigureTwoCountReadout) : Prop :=
  readout.GammaCountDomainAt ∧
    0 < readout.coldGammaAnisotropyValue ∧
      readout.warmGammaAnisotropyValue = 0

theorem positive_gamma_signal_does_not_supply_figure_two_quotient :
    NamedPositiveGammaAnisotropyAt namedGammaSignalWithWrongQuotient ∧
      ¬namedGammaSignalWithWrongQuotient.PrintedGammaAnisotropyFigureAt := by
  constructor
  · norm_num [NamedPositiveGammaAnisotropyAt, GammaCountDomainAt,
      namedGammaSignalWithWrongQuotient, selectedFigureReadout]
  · intro source
    have quotient := source.2.1
    change (1 : Real) / 2 = (4 - 3) / 4 at quotient
    norm_num at quotient

noncomputable def coldBranchesWithUnequalWarmRates :
    FigureTwoCountReadout :=
  { selectedFigureReadout with downwardFieldWarmBetaRateValue := 2 }

def NamedColdFieldAsymmetryAt (readout : FigureTwoCountReadout) : Prop :=
  readout.BetaCountDomainAt ∧
    readout.upwardFieldColdBetaRateValue /
          readout.warmBetaNormalizationValue < 1 ∧
      1 < readout.downwardFieldColdBetaRateValue /
          readout.warmBetaNormalizationValue

theorem cold_field_asymmetry_does_not_supply_warm_rate_convergence :
    NamedColdFieldAsymmetryAt coldBranchesWithUnequalWarmRates ∧
      ¬coldBranchesWithUnequalWarmRates.PrintedBetaFieldReversalFigureAt := by
  constructor
  · norm_num [NamedColdFieldAsymmetryAt, BetaCountDomainAt,
      coldBranchesWithUnequalWarmRates, selectedFigureReadout]
  · intro source
    norm_num [PrintedBetaFieldReversalFigureAt,
      coldBranchesWithUnequalWarmRates, selectedFigureReadout] at source

noncomputable def polarizedFigureWithNonNullControls :
    FigureTwoCountReadout :=
  { selectedFigureReadout with
    unpolarizedDiskAsymmetryValue := 1 / 10
    rubbedSaltAsymmetryValue := 1 / 10 }

theorem polarized_field_figures_do_not_supply_null_control_specimens :
    polarizedFigureWithNonNullControls.PrintedGammaAnisotropyFigureAt ∧
      polarizedFigureWithNonNullControls.PrintedBetaFieldReversalFigureAt ∧
        ¬polarizedFigureWithNonNullControls.NullUnpolarizedControlReadoutsAt := by
  constructor
  · norm_num [PrintedGammaAnisotropyFigureAt, GammaCountDomainAt,
      polarizedFigureWithNonNullControls, selectedFigureReadout]
    rfl
  constructor
  · norm_num [PrintedBetaFieldReversalFigureAt, BetaCountDomainAt,
      polarizedFigureWithNonNullControls, selectedFigureReadout]
  · intro controls
    norm_num [NullUnpolarizedControlReadoutsAt,
      polarizedFigureWithNonNullControls, selectedFigureReadout] at controls

end Countermodels

end FigureTwoCountReadout

structure WuExperimentFramework (T : Wu1957Types) where
  selectedDescription : T.Description
  cobalt60Sample : T.Sample
  polarizedState : T.SampleState
  warmState : T.SampleState
  roseGorterPreparation : T.Preparation
  demagnetizationIntervention : T.Intervention
  gammaPolarizationProcedure : T.Procedure
  betaCountingProcedure : T.Procedure
  cryostatApparatus : T.Apparatus
  nuclearPolarizationQuantity : T.Quantity
  betaAsymmetryQuantity : T.Quantity
  calibratedPolarizationValue : T.Value
  largeAsymmetryValue : T.Value
  gammaAnisotropyRecord : T.Record
  betaAsymmetryRecord : T.Record
  figureTwoCountReadout : FigureTwoCountReadout
  cobalt60BetaDecay : T.Decay
  gamowTellerInteraction : T.Interaction
  selectedWeakDecayLaw : T.Law
  spaceReflection : T.Transformation
  spinParallelMomentum : T.AngularConfiguration
  spinAntiparallelMomentum : T.AngularConfiguration
  betaAngularDistribution : T.Distribution
  parallelCountRate : T.CountRate
  antiparallelCountRate : T.CountRate
  nuclearSpin : T.SpinOrientation
  electronMomentum : T.MomentumDirection
  reflectedElectronMomentum : T.MomentumDirection
  upwardField : T.FieldDirection
  downwardField : T.FieldDirection
  unpolarizedDiskControl : T.ControlSpecimen
  rubbedSaltControl : T.ControlSpecimen
  alphaCoefficient : T.Coefficient
  betaCoefficient : T.Coefficient
  polarizationRatio : T.Ratio
  velocityRatio : T.Ratio
  coefficientRealValueAt : T.Coefficient -> Real
  ratioRealValueAt : T.Ratio -> Real
  coefficientRoughToleranceValueAt : T.Coefficient -> Real
  ratioRoughToleranceValueAt : T.Ratio -> Real
  parityConservingTensorCouplingValueAt : T.Interaction -> Real
  parityViolatingTensorCouplingValueAt : T.Interaction -> Real
  correctionSuite : T.CorrectionSuite
  experimentalRegime : T.Regime
  validity : ValidityContext T.Description T.Regime
  preparesAt :
    T.Preparation -> T.Sample -> T.SampleState -> T.Regime -> Prop
  performsAt :
    T.Procedure -> T.Apparatus -> T.Intervention -> T.Sample ->
      T.SampleState -> T.SampleState -> T.Record -> T.Regime -> Prop
  recordIndicatesAt : T.Record -> T.Quantity -> T.Value -> T.Regime -> Prop
  lawInvariantUnder : T.Law -> T.Transformation -> Prop
  configurationTransformsTo :
    T.Transformation -> T.AngularConfiguration ->
      T.AngularConfiguration -> Prop
  angularCountRate : T.Distribution -> T.AngularConfiguration -> T.CountRate
  configurationAdmissibleAt : T.AngularConfiguration -> T.Regime -> Prop
  physicalTransformation : T.Transformation -> Prop
  priorWeakParityEvidenceUndecidedAt : T.Regime -> Prop
  angularAsymmetryTestProposedAt :
    T.Decay -> T.Distribution -> T.Regime -> Prop
  allowedBetaDecayAt : T.Decay -> T.Regime -> Prop
  decayChangesSpinOneAt : T.Decay -> T.Regime -> Prop
  nuclearStateParityUnchangedAt : T.Decay -> T.Regime -> Prop
  gamowTellerClassifiedAt : T.Decay -> T.Interaction -> T.Regime -> Prop
  thinRadioactiveSurfaceLayerAt : T.Sample -> T.Regime -> Prop
  betaCounterInsideCryostatAt : T.Apparatus -> T.Regime -> Prop
  betaCounterStableAgainstMagneticAndTemperatureEffectsAt :
    T.Apparatus -> T.Regime -> Prop
  polarAndEquatorialGammaCountersInstalledAt :
    T.Apparatus -> T.Regime -> Prop
  gammaAnisotropyReliablePolarizationMeasureAt :
    T.Record -> T.Quantity -> T.Regime -> Prop
  bulkSusceptibilitySecondaryBecauseSurfaceHeatingAt :
    T.Sample -> T.Regime -> Prop
  gammaPhotopeakSelectionRejectsComptonAt :
    T.Apparatus -> T.Regime -> Prop
  asymmetryDisappearsWithGammaAnisotropyAt :
    T.Record -> T.Record -> T.Regime -> Prop
  warmCountingRatesIndependentOfFieldDirectionAt :
    T.Record -> T.FieldDirection -> T.FieldDirection -> T.Regime -> Prop
  countRateFavoredOverAt : T.CountRate -> T.CountRate -> T.Regime -> Prop
  emissionFavoredOppositeSpinAt :
    T.Decay -> T.SpinOrientation -> T.MomentumDirection -> T.Regime -> Prop
  asymmetrySignUnchangedUnderFieldReversalAt :
    T.Record -> T.FieldDirection -> T.FieldDirection -> T.Regime -> Prop
  fieldReversalExcludesRemanentMagnetizationAt :
    T.Sample -> T.Record -> T.Regime -> Prop
  controlSpecimenUnpolarizedAt : T.ControlSpecimen -> T.Regime -> Prop
  largeBetaAsymmetryAbsentForControlAt :
    T.ControlSpecimen -> T.Regime -> Prop
  transverseFieldDistortionExcludedAt :
    T.ControlSpecimen -> T.Record -> T.Regime -> Prop
  internalElectronPathEffectExcludedAt :
    T.ControlSpecimen -> T.Record -> T.Regime -> Prop
  spinIsAxialUnderParityAt :
    T.SpinOrientation -> T.Transformation -> T.Regime -> Prop
  momentumIsPolarUnderParityAt :
    T.MomentumDirection -> T.MomentumDirection -> T.Transformation ->
      T.Regime -> Prop
  configurationsRealizeOppositeAnglesAt :
    T.AngularConfiguration -> T.AngularConfiguration -> T.SpinOrientation ->
      T.MomentumDirection -> T.MomentumDirection -> T.Regime -> Prop
  weakDecayParityViolatedAt : T.Decay -> T.Regime -> Prop
  backscatteringCorrectionAppliedAt :
    T.CorrectionSuite -> T.Record -> T.Regime -> Prop
  supplementaryCorrectionExperimentsRequiredAt :
    T.CorrectionSuite -> T.Coefficient -> T.Regime -> Prop
  exactCoefficientEstablishedAt : T.Coefficient -> T.Regime -> Prop
  helium6RecoilConstraintImportedAt : T.Regime -> Prop
  leeOehmeYangComparisonImportedAt : T.Regime -> Prop
  chargeConjugationViolatedAt : T.Decay -> T.Regime -> Prop
  momentumDependenceCanTestTimeReversalAt :
    T.Coefficient -> T.Regime -> Prop
  timeReversalEstablishedAt : T.Decay -> T.Regime -> Prop
  timeReversalStudyDeferredAt : T.Decay -> T.Regime -> Prop
  rigorousFollowupChecksInitiatedAt : T.Regime -> Prop
  rigorousFollowupChecksCompletedAt : T.Regime -> Prop
  outcomePredictedBeforeEvidenceAt :
    WuHypothesis -> WuOutcome -> T.Record -> T.Regime -> Prop
  hypothesisAdjustedAfterEvidenceAt :
    WuHypothesis -> T.Record -> T.Regime -> Prop
  theoryUsesModel : WuModel -> WuTheory -> Prop
  modelRepresentsWorld : WuModel -> WuWorld -> T.Regime -> Prop
  theoryClaim : WuTheory -> WuClaim -> T.Regime -> Prop
  physicalClaim : WuWorld -> WuClaim -> T.Regime -> Prop

namespace WuExperimentFramework

variable {T : Wu1957Types}

/-- Wu's observed directional sign belongs to the signed real coefficient. -/
def alphaNegativeAt
    (framework : WuExperimentFramework T)
    (coefficient : T.Coefficient) (_regime : T.Regime) : Prop :=
  framework.coefficientRealValueAt coefficient < 0

/-- The quoted positive rough coefficient values describe magnitudes. -/
def coefficientApproximatelyAt
    (framework : WuExperimentFramework T)
    (coefficient : T.Coefficient) (reportedMagnitude : Real)
    (_regime : T.Regime) : Prop :=
  0 < reportedMagnitude ∧
    0 < framework.coefficientRoughToleranceValueAt coefficient ∧
      framework.coefficientRoughToleranceValueAt coefficient <
          reportedMagnitude ∧
        abs (abs (framework.coefficientRealValueAt coefficient) -
            reportedMagnitude) ≤
          framework.coefficientRoughToleranceValueAt coefficient

/-- Velocity and polarization ratios are signed physical values near a report. -/
def ratioApproximatelyAt
    (framework : WuExperimentFramework T)
    (ratio : T.Ratio) (reportedValue : Real)
    (_regime : T.Regime) : Prop :=
  0 < reportedValue ∧
    0 < framework.ratioRoughToleranceValueAt ratio ∧
      framework.ratioRoughToleranceValueAt ratio < reportedValue ∧
        |framework.ratioRealValueAt ratio - reportedValue| ≤
          framework.ratioRoughToleranceValueAt ratio

/-- The printed relation links signed coefficients and selected polarization. -/
def asymmetryParameterRelationAt
    (framework : WuExperimentFramework T)
    (alpha beta : T.Coefficient) (polarization : T.Ratio)
    (_regime : T.Regime) : Prop :=
  framework.coefficientRealValueAt alpha =
    framework.coefficientRealValueAt beta *
      framework.ratioRealValueAt polarization

/-- Opposite tensor-coupling signs mean an actually negative real product. -/
def tensorCouplingSignsOppositeAt
    (framework : WuExperimentFramework T)
    (interaction : T.Interaction) (_regime : T.Regime) : Prop :=
  framework.parityConservingTensorCouplingValueAt interaction *
      framework.parityViolatingTensorCouplingValueAt interaction < 0

def toValidityContext (framework : WuExperimentFramework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

def toReferenceCalibrationContext (framework : WuExperimentFramework T) :
    ReferenceCalibrationContext
      T.Sample T.SampleState T.Preparation T.Intervention T.Procedure
        T.Apparatus T.Quantity T.Value T.Record T.Regime where
  prepares := framework.preparesAt
  performs := framework.performsAt
  recordIndicates := framework.recordIndicatesAt

def toSymmetryContext (framework : WuExperimentFramework T) :
    PhysicalSymmetryContext
      T.Transformation T.Law T.AngularConfiguration T.Distribution
        T.CountRate T.Regime where
  lawInvariantUnder := framework.lawInvariantUnder
  stateTransformsTo := framework.configurationTransformsTo
  observableValue := framework.angularCountRate
  physicallyAdmissible := framework.configurationAdmissibleAt
  physicalTransformation := framework.physicalTransformation

def DecaySelectionSetup (framework : WuExperimentFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.experimentalRegime ∧
    framework.priorWeakParityEvidenceUndecidedAt
        framework.experimentalRegime ∧
      framework.angularAsymmetryTestProposedAt
          framework.cobalt60BetaDecay framework.betaAngularDistribution
            framework.experimentalRegime ∧
        framework.allowedBetaDecayAt
            framework.cobalt60BetaDecay framework.experimentalRegime ∧
          framework.decayChangesSpinOneAt
              framework.cobalt60BetaDecay framework.experimentalRegime ∧
            framework.nuclearStateParityUnchangedAt
              framework.cobalt60BetaDecay framework.experimentalRegime

def ApparatusSetup (framework : WuExperimentFramework T) : Prop :=
  framework.thinRadioactiveSurfaceLayerAt
      framework.cobalt60Sample framework.experimentalRegime ∧
    framework.betaCounterInsideCryostatAt
        framework.cryostatApparatus framework.experimentalRegime ∧
      framework.betaCounterStableAgainstMagneticAndTemperatureEffectsAt
          framework.cryostatApparatus framework.experimentalRegime ∧
        framework.polarAndEquatorialGammaCountersInstalledAt
            framework.cryostatApparatus framework.experimentalRegime ∧
          framework.gammaPhotopeakSelectionRejectsComptonAt
            framework.cryostatApparatus framework.experimentalRegime

def ParityTestKinematics (framework : WuExperimentFramework T) : Prop :=
  framework.physicalTransformation framework.spaceReflection ∧
    framework.spinIsAxialUnderParityAt
        framework.nuclearSpin framework.spaceReflection
          framework.experimentalRegime ∧
      framework.momentumIsPolarUnderParityAt
          framework.electronMomentum framework.reflectedElectronMomentum
            framework.spaceReflection framework.experimentalRegime ∧
        framework.configurationTransformsTo
            framework.spaceReflection framework.spinParallelMomentum
              framework.spinAntiparallelMomentum ∧
          framework.configurationsRealizeOppositeAnglesAt
            framework.spinParallelMomentum
              framework.spinAntiparallelMomentum framework.nuclearSpin
                framework.electronMomentum
                  framework.reflectedElectronMomentum
                    framework.experimentalRegime ∧
          framework.configurationAdmissibleAt
            framework.spinParallelMomentum framework.experimentalRegime ∧
          framework.configurationAdmissibleAt
            framework.spinAntiparallelMomentum framework.experimentalRegime

def ExperimentAndDecaySetup (framework : WuExperimentFramework T) : Prop :=
  framework.DecaySelectionSetup ∧
    framework.ApparatusSetup ∧
      framework.ParityTestKinematics

def DecayClassificationCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.ExperimentAndDecaySetup ->
    framework.gamowTellerClassifiedAt
      framework.cobalt60BetaDecay framework.gamowTellerInteraction
        framework.experimentalRegime

def EstablishedExperimentAndDecaySetup
    (framework : WuExperimentFramework T) : Prop :=
  framework.ExperimentAndDecaySetup ∧
    framework.gamowTellerClassifiedAt
      framework.cobalt60BetaDecay framework.gamowTellerInteraction
        framework.experimentalRegime

theorem selected_decay_and_test_setup_are_established
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (classification : framework.DecayClassificationCalculation) :
    framework.EstablishedExperimentAndDecaySetup :=
  ⟨setup, classification setup⟩

theorem established_test_retains_allowed_gamow_teller_classification
    (framework : WuExperimentFramework T)
    (result : framework.EstablishedExperimentAndDecaySetup) :
    framework.allowedBetaDecayAt
        framework.cobalt60BetaDecay framework.experimentalRegime ∧
      framework.gamowTellerClassifiedAt
        framework.cobalt60BetaDecay framework.gamowTellerInteraction
          framework.experimentalRegime := by
  rcases result with
    ⟨⟨⟨_valid, _prior, _proposed, allowed, _spinChange,
      _nuclearParity⟩, _apparatus, _kinematics⟩, gamowTeller⟩
  exact ⟨allowed, gamowTeller⟩

def PolarizationCalibrationResult
    (framework : WuExperimentFramework T) : Prop :=
  framework.preparesAt
      framework.roseGorterPreparation framework.cobalt60Sample
        framework.polarizedState framework.experimentalRegime ∧
    framework.performsAt
        framework.gammaPolarizationProcedure framework.cryostatApparatus
          framework.demagnetizationIntervention framework.cobalt60Sample
            framework.polarizedState framework.warmState
              framework.gammaAnisotropyRecord framework.experimentalRegime ∧
      framework.recordIndicatesAt
          framework.gammaAnisotropyRecord framework.nuclearPolarizationQuantity
            framework.calibratedPolarizationValue
              framework.experimentalRegime ∧
        framework.toReferenceCalibrationContext.CalibratedBy
            framework.gammaPolarizationProcedure
              framework.nuclearPolarizationQuantity
                framework.roseGorterPreparation
                  framework.calibratedPolarizationValue
                    framework.cobalt60Sample framework.experimentalRegime ∧
          framework.gammaAnisotropyReliablePolarizationMeasureAt
              framework.gammaAnisotropyRecord
                framework.nuclearPolarizationQuantity
                  framework.experimentalRegime ∧
            framework.bulkSusceptibilitySecondaryBecauseSurfaceHeatingAt
              framework.cobalt60Sample framework.experimentalRegime ∧
                framework.figureTwoCountReadout.PrintedGammaAnisotropyFigureAt

/-- Figure 2's printed gamma quotient is retained in the actual polarization
calibration result rather than only in an illustrative countermodel. -/
theorem polarization_calibration_retains_figure_two_gamma_quotient
    (framework : WuExperimentFramework T)
    (result : framework.PolarizationCalibrationResult) :
    framework.figureTwoCountReadout.PrintedGammaAnisotropyFigureAt :=
  result.2.2.2.2.2.2

theorem selected_gamma_run_realizes_nonvacuous_reference_calibration
    (framework : WuExperimentFramework T)
    (result : framework.PolarizationCalibrationResult) :
    framework.toReferenceCalibrationContext.ReferenceCalibrationRunAt
        framework.gammaPolarizationProcedure
          framework.nuclearPolarizationQuantity
            framework.roseGorterPreparation
              framework.calibratedPolarizationValue framework.cobalt60Sample
                framework.experimentalRegime ∧
      framework.toReferenceCalibrationContext.CalibratedBy
        framework.gammaPolarizationProcedure
          framework.nuclearPolarizationQuantity
            framework.roseGorterPreparation
              framework.calibratedPolarizationValue framework.cobalt60Sample
                framework.experimentalRegime := by
  rcases result with
    ⟨prepared, performed, indicated, calibrated, _reliable, _secondary⟩
  exact
    ⟨⟨framework.cryostatApparatus, framework.demagnetizationIntervention,
        framework.polarizedState, framework.warmState,
        framework.gammaAnisotropyRecord, prepared, performed, indicated⟩,
      calibrated⟩

def GammaPolarizationCalibrationCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedExperimentAndDecaySetup ->
    framework.PolarizationCalibrationResult

def EstablishedPolarizationCalibration
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedExperimentAndDecaySetup ∧
    framework.PolarizationCalibrationResult

theorem gamma_anisotropy_calibrates_selected_nuclear_polarization
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (classification : framework.DecayClassificationCalculation)
    (calibration : framework.GammaPolarizationCalibrationCalculation) :
    framework.EstablishedPolarizationCalibration := by
  have establishedSetup :=
    framework.selected_decay_and_test_setup_are_established
      setup classification
  exact ⟨establishedSetup, calibration establishedSetup⟩

theorem calibrated_gamma_record_indicates_selected_polarization
    (framework : WuExperimentFramework T)
    (result : framework.PolarizationCalibrationResult)
    (value : T.Value)
    (indication :
      framework.recordIndicatesAt
        framework.gammaAnisotropyRecord
          framework.nuclearPolarizationQuantity value
            framework.experimentalRegime) :
    value = framework.calibratedPolarizationValue := by
  rcases result with
    ⟨prepared, performed, _selectedIndication, calibrated, _reliable,
      _secondary⟩
  exact ReferenceCalibrationContext.calibration_fixes_reference_indications
    framework.toReferenceCalibrationContext
      framework.gammaPolarizationProcedure
        framework.nuclearPolarizationQuantity
          framework.roseGorterPreparation
            framework.calibratedPolarizationValue framework.cobalt60Sample
              framework.experimentalRegime calibrated
                framework.cryostatApparatus
                  framework.demagnetizationIntervention
                    framework.polarizedState framework.warmState
                      framework.gammaAnisotropyRecord
                        value prepared performed indication

def BetaRecordMeasurement (framework : WuExperimentFramework T) : Prop :=
  framework.performsAt
      framework.betaCountingProcedure framework.cryostatApparatus
        framework.demagnetizationIntervention framework.cobalt60Sample
          framework.polarizedState framework.warmState
            framework.betaAsymmetryRecord framework.experimentalRegime ∧
    framework.recordIndicatesAt
      framework.betaAsymmetryRecord framework.betaAsymmetryQuantity
        framework.largeAsymmetryValue framework.experimentalRegime

def SelectedAngularAsymmetry (framework : WuExperimentFramework T) : Prop :=
  framework.angularCountRate
      framework.betaAngularDistribution framework.spinParallelMomentum =
        framework.parallelCountRate ∧
    framework.angularCountRate
        framework.betaAngularDistribution
          framework.spinAntiparallelMomentum =
            framework.antiparallelCountRate ∧
      framework.parallelCountRate ≠ framework.antiparallelCountRate ∧
        framework.countRateFavoredOverAt
          framework.antiparallelCountRate framework.parallelCountRate
            framework.experimentalRegime

def TimeCorrelatedAsymmetryResult
    (framework : WuExperimentFramework T) : Prop :=
  framework.asymmetryDisappearsWithGammaAnisotropyAt
      framework.betaAsymmetryRecord framework.gammaAnisotropyRecord
        framework.experimentalRegime ∧
    framework.warmCountingRatesIndependentOfFieldDirectionAt
      framework.betaAsymmetryRecord framework.upwardField
        framework.downwardField framework.experimentalRegime ∧
      framework.figureTwoCountReadout.PrintedBetaFieldReversalFigureAt

def DirectionalAsymmetryResult
    (framework : WuExperimentFramework T) : Prop :=
  framework.alphaNegativeAt
      framework.alphaCoefficient framework.experimentalRegime ∧
    framework.emissionFavoredOppositeSpinAt
      framework.cobalt60BetaDecay framework.nuclearSpin
        framework.reflectedElectronMomentum framework.experimentalRegime

def BetaAsymmetryObservationCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedPolarizationCalibration ->
    framework.BetaRecordMeasurement ∧
      framework.SelectedAngularAsymmetry ∧
        framework.TimeCorrelatedAsymmetryResult ∧
          framework.DirectionalAsymmetryResult


/-- Original p. 1414: the recorded branches, calibration, time correlation
and directional interpretation are independent inputs. No physical rate
inequality is supplied by this more explicit observation calculation. -/
def BoundedBetaObservationCalculation
    (framework : WuExperimentFramework T) (encode : T.CountRate → Real)
    (budget : RateRecordInference.ErrorBudget) (configuration : RateRecordInference.Configuration) : Prop :=
  framework.EstablishedPolarizationCalibration →
    framework.BetaRecordMeasurement ∧
      framework.angularCountRate framework.betaAngularDistribution framework.spinParallelMomentum =
        framework.parallelCountRate ∧
      framework.angularCountRate framework.betaAngularDistribution framework.spinAntiparallelMomentum =
        framework.antiparallelCountRate ∧
      (RateRecordInference.records budget).RecordFiberAt ()
        (framework.figureTwoCountReadout.upwardFieldColdBetaRateValue,
          framework.figureTwoCountReadout.downwardFieldColdBetaRateValue) configuration ∧
      configuration.forwardMean = encode framework.parallelCountRate ∧
      configuration.reflectedMean = encode framework.antiparallelCountRate ∧
      budget.forward + budget.reflected <
        |framework.figureTwoCountReadout.downwardFieldColdBetaRateValue -
          framework.figureTwoCountReadout.upwardFieldColdBetaRateValue| ∧
      framework.countRateFavoredOverAt framework.antiparallelCountRate framework.parallelCountRate
        framework.experimentalRegime ∧
      framework.TimeCorrelatedAsymmetryResult ∧ framework.DirectionalAsymmetryResult

theorem bounded_observation_reconstructs_the_beta_calculation
    (framework : WuExperimentFramework T) (encode : T.CountRate → Real)
    (budget : RateRecordInference.ErrorBudget) (configuration : RateRecordInference.Configuration)
    (calculation : framework.BoundedBetaObservationCalculation encode budget configuration) :
    framework.BetaAsymmetryObservationCalculation := by
  intro calibration
  obtain ⟨measurement, forward, reflected, compatible, forwardMean, reflectedMean,
    separated, favored, temporal, directional⟩ := calculation calibration
  have separation := RateRecordInference.a_separated_inhabited_record_excludes_equal_mean_rates
    budget _ ⟨configuration, compatible⟩ separated
  have unequal := RateRecordInference.a_separated_record_distinguishes_the_bound_physical_rates
    encode framework.parallelCountRate framework.antiparallelCountRate budget _ configuration
    separation compatible forwardMean reflectedMean
  exact ⟨measurement, ⟨forward, reflected, unequal, favored⟩, temporal, directional⟩


def EstablishedBetaAsymmetry (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedPolarizationCalibration ∧
    framework.BetaRecordMeasurement ∧
      framework.SelectedAngularAsymmetry ∧
        framework.TimeCorrelatedAsymmetryResult ∧
          framework.DirectionalAsymmetryResult

/-- The selected beta measurement retains both cold directional branches and
their common warm count-rate normalization from the original Fig. 2. -/
theorem beta_asymmetry_retains_figure_two_field_reversal
    (framework : WuExperimentFramework T)
    (result : framework.EstablishedBetaAsymmetry) :
    framework.figureTwoCountReadout.PrintedBetaFieldReversalFigureAt :=
  result.2.2.2.1.2.2

theorem beta_record_establishes_time_correlated_directional_asymmetry
    (framework : WuExperimentFramework T)
    (calibration : framework.EstablishedPolarizationCalibration)
    (observation : framework.BetaAsymmetryObservationCalculation) :
    framework.EstablishedBetaAsymmetry := by
  rcases observation calibration with
    ⟨measurement, angular, temporal, directional⟩
  exact ⟨calibration, measurement, angular, temporal, directional⟩

def ArtifactControlObservations
    (framework : WuExperimentFramework T) : Prop :=
  framework.asymmetrySignUnchangedUnderFieldReversalAt
      framework.betaAsymmetryRecord framework.upwardField
        framework.downwardField framework.experimentalRegime ∧
    framework.controlSpecimenUnpolarizedAt
        framework.unpolarizedDiskControl framework.experimentalRegime ∧
      framework.largeBetaAsymmetryAbsentForControlAt
          framework.unpolarizedDiskControl framework.experimentalRegime ∧
        framework.controlSpecimenUnpolarizedAt
            framework.rubbedSaltControl framework.experimentalRegime ∧
          framework.largeBetaAsymmetryAbsentForControlAt
            framework.rubbedSaltControl framework.experimentalRegime ∧
              framework.figureTwoCountReadout.NullUnpolarizedControlReadoutsAt

/-- The two null specimens are independently retained as actual zero-valued
control readouts rather than inferred from gamma calibration or field reversal. -/
theorem artifact_observations_retain_both_null_control_readouts
    (framework : WuExperimentFramework T)
    (observations : framework.ArtifactControlObservations) :
    framework.figureTwoCountReadout.NullUnpolarizedControlReadoutsAt :=
  observations.2.2.2.2.2

def ControlObservationCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedBetaAsymmetry ->
    framework.ArtifactControlObservations

def SelectedArtifactExclusions
    (framework : WuExperimentFramework T) : Prop :=
  framework.fieldReversalExcludesRemanentMagnetizationAt
      framework.cobalt60Sample framework.betaAsymmetryRecord
        framework.experimentalRegime ∧
    framework.transverseFieldDistortionExcludedAt
        framework.unpolarizedDiskControl framework.betaAsymmetryRecord
          framework.experimentalRegime ∧
      framework.internalElectronPathEffectExcludedAt
        framework.rubbedSaltControl framework.betaAsymmetryRecord
          framework.experimentalRegime

def ArtifactExclusionCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.ArtifactControlObservations ->
    framework.SelectedArtifactExclusions

def EstablishedArtifactControls (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedBetaAsymmetry ∧
    framework.ArtifactControlObservations ∧
      framework.SelectedArtifactExclusions

theorem reversal_and_unpolarized_specimens_exclude_selected_artifacts
    (framework : WuExperimentFramework T)
    (asymmetry : framework.EstablishedBetaAsymmetry)
    (controlObservations : framework.ControlObservationCalculation)
    (artifactExclusion : framework.ArtifactExclusionCalculation) :
    framework.EstablishedArtifactControls := by
  have observations := controlObservations asymmetry
  exact ⟨asymmetry, observations, artifactExclusion observations⟩

theorem established_beta_asymmetry_retains_experiment_setup
    (framework : WuExperimentFramework T)
    (asymmetry : framework.EstablishedBetaAsymmetry) :
    framework.ExperimentAndDecaySetup :=
  asymmetry.1.1.1


/-- Journal p. 1414, Fig. 2. This quantitative bridge replaces a supplied
mean-rate inequality by explicit calibrated error bounds on the two reported
branches. The numerical encoding need not be injective: unequal encoded
mean rates already exclude equality of the physical rates. -/
theorem bounded_figure_two_records_refute_angular_invariance
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (encode : T.CountRate → Real) (budget : RateRecordInference.ErrorBudget)
    (configuration : RateRecordInference.Configuration)
    (compatible : (RateRecordInference.records budget).RecordFiberAt ()
      (framework.figureTwoCountReadout.upwardFieldColdBetaRateValue,
        framework.figureTwoCountReadout.downwardFieldColdBetaRateValue) configuration)
    (forwardMean : configuration.forwardMean =
      encode (framework.angularCountRate framework.betaAngularDistribution framework.spinParallelMomentum))
    (reflectedMean : configuration.reflectedMean =
      encode (framework.angularCountRate framework.betaAngularDistribution framework.spinAntiparallelMomentum))
    (separated : budget.forward + budget.reflected <
      |framework.figureTwoCountReadout.downwardFieldColdBetaRateValue -
        framework.figureTwoCountReadout.upwardFieldColdBetaRateValue|) :
    ¬framework.toSymmetryContext.ObservableInvariant
      framework.spaceReflection framework.betaAngularDistribution := by
  rcases setup.2.2 with
    ⟨_physical, _axial, _polar, transforms, _oppositeAngles,
      _parallelAdmissible, _antiparallelAdmissible⟩
  have separation := RateRecordInference.a_separated_inhabited_record_excludes_equal_mean_rates
    budget _ ⟨configuration, compatible⟩ separated
  exact RateRecordInference.a_separated_record_refutes_the_selected_observable_invariance
    framework.toSymmetryContext encode framework.spaceReflection framework.betaAngularDistribution
    framework.spinParallelMomentum framework.spinAntiparallelMomentum budget _ configuration
    separation compatible forwardMean reflectedMean transforms


theorem observed_angular_asymmetry_negates_parity_invariant_distribution
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (asymmetry : framework.SelectedAngularAsymmetry) :
    ¬framework.toSymmetryContext.ObservableInvariant
      framework.spaceReflection framework.betaAngularDistribution := by
  intro invariant
  rcases setup.2.2 with
    ⟨_physical, _axial, _polar, transforms, _oppositeAngles,
      _parallelAdmissible, _antiparallelAdmissible⟩
  rcases asymmetry with
    ⟨parallelAssignment, antiparallelAssignment, unequal, _favored⟩
  have transformedRatesEqual :=
    invariant framework.spinParallelMomentum
      framework.spinAntiparallelMomentum transforms
  exact unequal
    (parallelAssignment.symm.trans
      (transformedRatesEqual.trans antiparallelAssignment))

def ParityConservationPredictionCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedExperimentAndDecaySetup ->
    framework.toSymmetryContext.PhysicalSymmetry
        framework.selectedWeakDecayLaw framework.spaceReflection ->
      framework.toSymmetryContext.ObservableInvariant
        framework.spaceReflection framework.betaAngularDistribution

def ParityViolationInterpretationCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedBetaAsymmetry ->
    framework.EstablishedArtifactControls ->
      framework.toSymmetryContext.ExplicitlyBroken
          framework.selectedWeakDecayLaw framework.spaceReflection ->
        framework.weakDecayParityViolatedAt
          framework.cobalt60BetaDecay framework.experimentalRegime

def EstablishedParityViolation (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedArtifactControls ∧
    ¬framework.toSymmetryContext.ObservableInvariant
        framework.spaceReflection framework.betaAngularDistribution ∧
      framework.toSymmetryContext.ExplicitlyBroken
          framework.selectedWeakDecayLaw framework.spaceReflection ∧
        framework.weakDecayParityViolatedAt
          framework.cobalt60BetaDecay framework.experimentalRegime

theorem controlled_asymmetry_establishes_beta_decay_parity_violation
    (framework : WuExperimentFramework T)
    (controls : framework.EstablishedArtifactControls)
    (prediction : framework.ParityConservationPredictionCalculation)
    (interpretation : framework.ParityViolationInterpretationCalculation) :
    framework.EstablishedParityViolation := by
  have asymmetry := controls.1
  have setup := framework.established_beta_asymmetry_retains_experiment_setup
    asymmetry
  have establishedSetup : framework.EstablishedExperimentAndDecaySetup :=
    asymmetry.1.1
  have notObservableInvariant :=
    framework.observed_angular_asymmetry_negates_parity_invariant_distribution
      setup asymmetry.2.2.1
  have physicalParity :
      framework.physicalTransformation framework.spaceReflection :=
    setup.2.2.1
  have notLawInvariant :
      ¬framework.lawInvariantUnder
        framework.selectedWeakDecayLaw framework.spaceReflection := by
    intro lawInvariant
    have physicalSymmetry :
        framework.toSymmetryContext.PhysicalSymmetry
          framework.selectedWeakDecayLaw framework.spaceReflection :=
      ⟨physicalParity, lawInvariant⟩
    exact notObservableInvariant (prediction establishedSetup physicalSymmetry)
  have explicitBreaking :
      framework.toSymmetryContext.ExplicitlyBroken
        framework.selectedWeakDecayLaw framework.spaceReflection :=
    ⟨physicalParity, notLawInvariant⟩
  exact
    ⟨controls, notObservableInvariant, explicitBreaking,
      interpretation asymmetry controls explicitBreaking⟩


/-- The complete selected parity route begins with bounded records rather
than an assumed angular inequality; all three artifact controls and the
physical-law and interpretation bridges remain required. -/
theorem bounded_records_and_selected_controls_establish_beta_decay_parity_violation
    (framework : WuExperimentFramework T) (encode : T.CountRate → Real)
    (budget : RateRecordInference.ErrorBudget) (configuration : RateRecordInference.Configuration)
    (calibration : framework.EstablishedPolarizationCalibration)
    (observation : framework.BoundedBetaObservationCalculation encode budget configuration)
    (controlObservations : framework.ControlObservationCalculation)
    (artifactExclusion : framework.ArtifactExclusionCalculation)
    (prediction : framework.ParityConservationPredictionCalculation)
    (interpretation : framework.ParityViolationInterpretationCalculation) :
    framework.EstablishedParityViolation := by
  have beta := framework.beta_record_establishes_time_correlated_directional_asymmetry calibration
    (framework.bounded_observation_reconstructs_the_beta_calculation encode budget configuration observation)
  have controls := framework.reversal_and_unpolarized_specimens_exclude_selected_artifacts
    beta controlObservations artifactExclusion
  exact framework.controlled_asymmetry_establishes_beta_decay_parity_violation
    controls prediction interpretation


def toModelExclusionContext (framework : WuExperimentFramework T) :
    ModelExclusionContext WuHypothesis T.Record T.Regime where
  modelEvidence :=
    { accessible := fun record regime =>
        record = framework.betaAsymmetryRecord ∧
          framework.validity.validAt framework.selectedDescription regime
      obtains := fun record regime =>
        record = framework.betaAsymmetryRecord ∧
          framework.performsAt
            framework.betaCountingProcedure framework.cryostatApparatus
              framework.demagnetizationIntervention framework.cobalt60Sample
                framework.polarizedState framework.warmState record regime
      supportsModel := fun record hypothesis regime =>
        record = framework.betaAsymmetryRecord ∧
          match hypothesis with
          | .parityConserving =>
              framework.toSymmetryContext.PhysicalSymmetry
                framework.selectedWeakDecayLaw framework.spaceReflection
          | .parityViolating =>
              framework.weakDecayParityViolatedAt
                framework.cobalt60BetaDecay regime }
  rulesOutModel := fun record hypothesis _regime =>
    record = framework.betaAsymmetryRecord ∧
      hypothesis = .parityConserving ∧
        framework.toSymmetryContext.ExplicitlyBroken
          framework.selectedWeakDecayLaw framework.spaceReflection

theorem parity_result_discriminates_conserving_and_violating_hypotheses
    (framework : WuExperimentFramework T)
    (result : framework.EstablishedParityViolation) :
    framework.toModelExclusionContext.Discriminates
      framework.betaAsymmetryRecord .parityViolating .parityConserving
        framework.experimentalRegime ∧
      framework.toModelExclusionContext.rulesOutModel
        framework.betaAsymmetryRecord .parityConserving
          framework.experimentalRegime := by
  rcases result with
    ⟨controls, _notObservableInvariant, explicitBreaking, localViolation⟩
  have asymmetry := controls.1
  have setup := framework.established_beta_asymmetry_retains_experiment_setup
    asymmetry
  have valid := setup.1.1
  have betaMeasurement := asymmetry.2.1
  have violatingSupport :
      framework.toModelExclusionContext.SupportsModel
        framework.betaAsymmetryRecord .parityViolating
          framework.experimentalRegime := by
    exact
      ⟨⟨rfl, valid⟩, ⟨rfl, betaMeasurement.1⟩, ⟨rfl, localViolation⟩⟩
  have conservingUnsupported :
      ¬framework.toModelExclusionContext.SupportsModel
        framework.betaAsymmetryRecord .parityConserving
          framework.experimentalRegime := by
    intro support
    exact explicitBreaking.2 support.2.2.2.2
  exact
    ⟨Or.inl ⟨violatingSupport, conservingUnsupported⟩,
      ⟨rfl, rfl, explicitBreaking⟩⟩

/-! ## Neutral calibrated-control inference adapter -/

def toExperimentalInferenceContext
    (framework : WuExperimentFramework T) :
    ExperimentalInferenceContext
      T.Sample T.Record WuExperimentalControl T.Record T.Value
        WuControlResult WuArtifactAlternative T.Decay T.Regime where
  experimentAdmissibleAt := fun sample regime =>
    sample = framework.cobalt60Sample ∧
      regime = framework.experimentalRegime ∧
        framework.validity.validAt framework.selectedDescription regime
  calibrationPerformedAt := fun calibration sample regime =>
    calibration = framework.gammaAnisotropyRecord ∧
      sample = framework.cobalt60Sample ∧
        regime = framework.experimentalRegime ∧
          framework.preparesAt
              framework.roseGorterPreparation sample framework.polarizedState
                regime ∧
            framework.performsAt
              framework.gammaPolarizationProcedure framework.cryostatApparatus
                framework.demagnetizationIntervention sample
                  framework.polarizedState framework.warmState calibration
                    regime
  calibrationAppliesToAt := fun calibration sample record regime =>
    calibration = framework.gammaAnisotropyRecord ∧
      sample = framework.cobalt60Sample ∧
        record = framework.betaAsymmetryRecord ∧
          regime = framework.experimentalRegime ∧
            framework.gammaAnisotropyReliablePolarizationMeasureAt
                calibration framework.nuclearPolarizationQuantity regime ∧
              framework.toReferenceCalibrationContext.CalibratedBy
                framework.gammaPolarizationProcedure
                  framework.nuclearPolarizationQuantity
                    framework.roseGorterPreparation
                      framework.calibratedPolarizationValue sample regime
  recordObtainedAt := fun sample record regime =>
    sample = framework.cobalt60Sample ∧
      record = framework.betaAsymmetryRecord ∧
        regime = framework.experimentalRegime ∧
          framework.performsAt
            framework.betaCountingProcedure framework.cryostatApparatus
              framework.demagnetizationIntervention sample
                framework.polarizedState framework.warmState record regime
  recordIndicatesAt := fun record value regime =>
    framework.recordIndicatesAt
      record framework.betaAsymmetryQuantity value regime
  controlResultObservedAt := fun control result sample regime =>
    match control, result with
    | .fieldReversal, .reversalStable =>
        sample = framework.cobalt60Sample ∧
          regime = framework.experimentalRegime ∧
            framework.asymmetrySignUnchangedUnderFieldReversalAt
              framework.betaAsymmetryRecord framework.upwardField
                framework.downwardField regime
    | .unpolarizedDisk, .diskNull =>
        sample = framework.cobalt60Sample ∧
          regime = framework.experimentalRegime ∧
            framework.controlSpecimenUnpolarizedAt
                framework.unpolarizedDiskControl regime ∧
              framework.largeBetaAsymmetryAbsentForControlAt
                framework.unpolarizedDiskControl regime
    | .rubbedSalt, .saltNull =>
        sample = framework.cobalt60Sample ∧
          regime = framework.experimentalRegime ∧
            framework.controlSpecimenUnpolarizedAt
                framework.rubbedSaltControl regime ∧
              framework.largeBetaAsymmetryAbsentForControlAt
                framework.rubbedSaltControl regime
    | _, _ => False
  alternativeConsideredAt := fun _alternative sample value regime =>
    sample = framework.cobalt60Sample ∧
      value = framework.largeAsymmetryValue ∧
        regime = framework.experimentalRegime
  controlExcludesAlternativeAt :=
    fun control result alternative sample value regime =>
      match control, result, alternative with
      | .fieldReversal, .reversalStable, .remanentMagnetization =>
          sample = framework.cobalt60Sample ∧
            value = framework.largeAsymmetryValue ∧
              regime = framework.experimentalRegime ∧
                framework.fieldReversalExcludesRemanentMagnetizationAt
                  sample framework.betaAsymmetryRecord regime
      | .unpolarizedDisk, .diskNull, .transverseFieldDistortion =>
          sample = framework.cobalt60Sample ∧
            value = framework.largeAsymmetryValue ∧
              regime = framework.experimentalRegime ∧
                framework.transverseFieldDistortionExcludedAt
                  framework.unpolarizedDiskControl
                    framework.betaAsymmetryRecord regime
      | .rubbedSalt, .saltNull, .internalElectronPathEffect =>
          sample = framework.cobalt60Sample ∧
            value = framework.largeAsymmetryValue ∧
              regime = framework.experimentalRegime ∧
                framework.internalElectronPathEffectExcludedAt
                  framework.rubbedSaltControl framework.betaAsymmetryRecord
                    regime
      | _, _, _ => False
  interpretationAdmissibleAt := fun record value decay regime =>
    record = framework.betaAsymmetryRecord ∧
      value = framework.largeAsymmetryValue ∧
        decay = framework.cobalt60BetaDecay ∧
          regime = framework.experimentalRegime ∧
            framework.toSymmetryContext.ExplicitlyBroken
              framework.selectedWeakDecayLaw framework.spaceReflection
  phenomenonDetectedAt := framework.weakDecayParityViolatedAt

def selectedWuArtifactAlternative
    (_alternative : WuArtifactAlternative) : Prop :=
  True

theorem established_parity_result_realizes_controlled_experimental_detection
    (framework : WuExperimentFramework T)
    (result : framework.EstablishedParityViolation) :
    framework.toExperimentalInferenceContext
      |>.EstablishedControlledDetectionAt
        selectedWuArtifactAlternative framework.cobalt60Sample
          framework.gammaAnisotropyRecord framework.betaAsymmetryRecord
            framework.largeAsymmetryValue framework.cobalt60BetaDecay
              framework.experimentalRegime := by
  rcases result with
    ⟨artifactControls, _notInvariant, explicitBreaking, parityViolation⟩
  rcases artifactControls with
    ⟨asymmetry, controlObservations, artifactExclusions⟩
  rcases asymmetry with
    ⟨calibration, betaMeasurement, _angular, _temporal, _directional⟩
  rcases calibration with ⟨establishedSetup, calibrationResult⟩
  rcases establishedSetup with ⟨experimentSetup, _classification⟩
  rcases calibrationResult with
    ⟨prepared, gammaRun, _gammaIndication, calibrated,
      reliableCalibration, _secondary⟩
  rcases betaMeasurement with ⟨betaRun, betaIndication⟩
  rcases controlObservations with
    ⟨reversalStable, diskUnpolarized, diskNull, saltUnpolarized, saltNull,
      _nullControlReadouts⟩
  rcases artifactExclusions with
    ⟨remanenceExcluded, transverseExcluded, pathEffectExcluded⟩
  have valid := experimentSetup.1.1
  have experimentAdmissible :
      framework.toExperimentalInferenceContext.experimentAdmissibleAt
        framework.cobalt60Sample framework.experimentalRegime :=
    ⟨rfl, rfl, valid⟩
  have calibratedReadout :
      framework.toExperimentalInferenceContext.CalibratedReadoutAt
        framework.cobalt60Sample framework.gammaAnisotropyRecord
          framework.betaAsymmetryRecord framework.largeAsymmetryValue
            framework.experimentalRegime :=
    ⟨experimentAdmissible,
      ⟨rfl, rfl, rfl, prepared, gammaRun⟩,
      ⟨rfl, rfl, rfl, rfl, reliableCalibration, calibrated⟩,
      ⟨rfl, rfl, rfl, betaRun⟩, betaIndication⟩
  have selectedExclusions :
      framework.toExperimentalInferenceContext.SelectedAlternativesExcludedAt
        selectedWuArtifactAlternative framework.cobalt60Sample
          framework.largeAsymmetryValue framework.experimentalRegime := by
    constructor
    · constructor
      · exact ⟨.remanentMagnetization, trivial⟩
      · intro alternative _selected
        exact ⟨rfl, rfl, rfl⟩
    · intro alternative _selected
      cases alternative with
      | remanentMagnetization =>
          exact
            ⟨.fieldReversal, .reversalStable,
              ⟨⟨rfl, rfl, rfl⟩,
                ⟨experimentAdmissible,
                  ⟨rfl, rfl, reversalStable⟩⟩,
                ⟨rfl, rfl, rfl, remanenceExcluded⟩⟩⟩
      | transverseFieldDistortion =>
          exact
            ⟨.unpolarizedDisk, .diskNull,
              ⟨⟨rfl, rfl, rfl⟩,
                ⟨experimentAdmissible,
                  ⟨rfl, rfl, diskUnpolarized, diskNull⟩⟩,
                ⟨rfl, rfl, rfl, transverseExcluded⟩⟩⟩
      | internalElectronPathEffect =>
          exact
            ⟨.rubbedSalt, .saltNull,
              ⟨⟨rfl, rfl, rfl⟩,
                ⟨experimentAdmissible,
                  ⟨rfl, rfl, saltUnpolarized, saltNull⟩⟩,
                ⟨rfl, rfl, rfl, pathEffectExcluded⟩⟩⟩
  have controlled :
      framework.toExperimentalInferenceContext.ControlledCalibratedReadoutAt
        selectedWuArtifactAlternative framework.cobalt60Sample
          framework.gammaAnisotropyRecord framework.betaAsymmetryRecord
            framework.largeAsymmetryValue framework.experimentalRegime :=
    ⟨calibratedReadout, selectedExclusions⟩
  exact
    framework.toExperimentalInferenceContext
      |>.controlled_calibrated_readout_with_bridges_establishes_detection
        selectedWuArtifactAlternative framework.cobalt60Sample
          framework.gammaAnisotropyRecord framework.betaAsymmetryRecord
            framework.largeAsymmetryValue framework.cobalt60BetaDecay
              framework.experimentalRegime controlled
                (by
                  intro _controlled
                  exact ⟨rfl, rfl, rfl, rfl, explicitBreaking⟩)
                (by
                  intro _admissible
                  exact parityViolation)

theorem established_parity_result_realizes_controlled_symmetry_falsification
    (framework : WuExperimentFramework T)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.EstablishedParityViolation) :
    ControlledSymmetryFalsificationAt
      framework.toExperimentalInferenceContext framework.toSymmetryContext
        selectedWuArtifactAlternative framework.cobalt60Sample
          framework.gammaAnisotropyRecord framework.betaAsymmetryRecord
            framework.largeAsymmetryValue framework.cobalt60BetaDecay
              framework.selectedWeakDecayLaw framework.spaceReflection
                framework.betaAngularDistribution
                  framework.spinParallelMomentum
                    framework.spinAntiparallelMomentum
                      framework.experimentalRegime := by
  have established :=
    framework.established_parity_result_realizes_controlled_experimental_detection
      result
  rcases result with
    ⟨artifactControls, _notObservableInvariant, _explicitBreaking,
      _parityViolation⟩
  have asymmetry := artifactControls.1
  have establishedSetup := asymmetry.1.1
  have experimentSetup := establishedSetup.1
  rcases experimentSetup.2.2 with
    ⟨physical, _axial, _polar, transforms, _oppositeAngles,
      parallelAdmissible, antiparallelAdmissible⟩
  rcases asymmetry.2.2.1 with
    ⟨parallelAssignment, antiparallelAssignment, unequal, _favored⟩
  have invariantPrediction :
      InvariantLawPredictsEqualSelectedValuesAt
        framework.toSymmetryContext framework.selectedWeakDecayLaw
          framework.spaceReflection framework.betaAngularDistribution
            framework.spinParallelMomentum
              framework.spinAntiparallelMomentum
                framework.experimentalRegime := by
    refine
      ⟨transforms, parallelAdmissible, antiparallelAdmissible, ?_⟩
    intro invariant
    have physicalSymmetry :
        framework.toSymmetryContext.PhysicalSymmetry
          framework.selectedWeakDecayLaw framework.spaceReflection :=
      ⟨physical, invariant⟩
    exact
      prediction establishedSetup physicalSymmetry
        framework.spinParallelMomentum framework.spinAntiparallelMomentum
          transforms
  have distinction :
      ControlledDetectionDistinguishesSelectedValuesAt
        framework.toExperimentalInferenceContext framework.toSymmetryContext
          selectedWuArtifactAlternative framework.cobalt60Sample
            framework.gammaAnisotropyRecord framework.betaAsymmetryRecord
              framework.largeAsymmetryValue framework.cobalt60BetaDecay
                framework.betaAngularDistribution
                  framework.spinParallelMomentum
                    framework.spinAntiparallelMomentum
                      framework.experimentalRegime := by
    intro _established observedEquality
    exact unequal
      (parallelAssignment.symm.trans
        (observedEquality.trans antiparallelAssignment))
  exact
    controlled_distinction_refutes_invariant_physical_symmetry
      framework.toExperimentalInferenceContext framework.toSymmetryContext
        selectedWuArtifactAlternative framework.cobalt60Sample
          framework.gammaAnisotropyRecord framework.betaAsymmetryRecord
            framework.largeAsymmetryValue framework.cobalt60BetaDecay
              framework.selectedWeakDecayLaw framework.spaceReflection
                framework.betaAngularDistribution
                  framework.spinParallelMomentum
                    framework.spinAntiparallelMomentum
                      framework.experimentalRegime established physical
                        invariantPrediction distinction

/-! ## Shared controlled-symmetry technical framework -/

def toControlledSymmetryFalsificationContext
    (framework : WuExperimentFramework T) :
    ControlledSymmetryFalsificationContext
      T.Sample T.Record WuExperimentalControl T.Record T.Value WuControlResult
        WuArtifactAlternative T.Decay T.Transformation T.Law
          T.AngularConfiguration T.Distribution T.CountRate T.Regime where
  selectedAlternative := selectedWuArtifactAlternative
  selectedExperiment := framework.cobalt60Sample
  selectedCalibration := framework.gammaAnisotropyRecord
  selectedRecord := framework.betaAsymmetryRecord
  selectedReadout := framework.largeAsymmetryValue
  selectedPhenomenon := framework.cobalt60BetaDecay
  selectedLaw := framework.selectedWeakDecayLaw
  selectedTransformation := framework.spaceReflection
  selectedObservable := framework.betaAngularDistribution
  selectedInitialState := framework.spinParallelMomentum
  selectedTransformedState := framework.spinAntiparallelMomentum
  selectedRegime := framework.experimentalRegime
  experimental := framework.toExperimentalInferenceContext
  symmetry := framework.toSymmetryContext

def controlledSymmetryFalsificationModel
    (framework : WuExperimentFramework T) :
    ControlledSymmetryFalsificationModel
      T.Sample T.Record WuExperimentalControl T.Record T.Value WuControlResult
        WuArtifactAlternative T.Decay T.Transformation T.Law
          T.AngularConfiguration T.Distribution T.CountRate T.Regime :=
  framework.toControlledSymmetryFalsificationContext.selectedModel

theorem controlled_symmetry_falsification_model_retains_wu_semantics
    (framework : WuExperimentFramework T) :
    framework.toControlledSymmetryFalsificationContext
      |>.SelectedControlledSymmetrySemanticsAt
        framework.controlledSymmetryFalsificationModel :=
  rfl

/--
The source derivation retains the selected cobalt setup, gamma calibration,
beta-asymmetry observation, three control families, and reflection
interpretation, but no shared explanation or terminal parity result.
-/
def wuParityFalsificationDerivationObtains
    (framework : WuExperimentFramework T) :
    WuParityFalsificationDerivation -> Prop
  | .orientedCobaltBetaAsymmetry =>
      framework.ExperimentAndDecaySetup /\
        framework.DecayClassificationCalculation /\
          framework.GammaPolarizationCalibrationCalculation /\
            framework.BetaAsymmetryObservationCalculation /\
              framework.ControlObservationCalculation /\
                framework.ArtifactExclusionCalculation /\
                  framework.ParityConservationPredictionCalculation /\
                    framework.ParityViolationInterpretationCalculation

/--
The selected cobalt experiment and parity-related angular configurations are
fixed before any beta-asymmetry, artifact-exclusion, or breaking conclusion.
-/
theorem wu_inputs_realize_selected_controlled_symmetry_test_setup
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup) :
    framework.toControlledSymmetryFalsificationContext
      |>.SelectedPhysicalTestSetupAt
        framework.controlledSymmetryFalsificationModel := by
  rcases setup with ⟨decaySetup, _apparatus, kinematics⟩
  rcases kinematics with
    ⟨physical, _axial, _polar, transforms, _oppositeAngles,
      initialAdmissible, transformedAdmissible⟩
  exact
    ⟨rfl, ⟨rfl, rfl, decaySetup.1⟩, physical, transforms,
      initialAdmissible, transformedAdmissible⟩

/--
Physical Review 105 (1957), pp. 1413-1414: the selected cobalt setup, gamma
polarization calibration, beta asymmetry, field reversal and unpolarized
specimen controls, and reflection prediction construct the shared route
without consuming the terminal parity-violation result.
-/
theorem wu_source_inputs_make_shared_controlled_symmetry_route_applicable
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (classification : framework.DecayClassificationCalculation)
    (calibration : framework.GammaPolarizationCalibrationCalculation)
    (observation : framework.BetaAsymmetryObservationCalculation)
    (controlObservations : framework.ControlObservationCalculation)
    (artifactExclusion : framework.ArtifactExclusionCalculation)
    (prediction : framework.ParityConservationPredictionCalculation)
    (interpretation : framework.ParityViolationInterpretationCalculation) :
    framework.toControlledSymmetryFalsificationContext
      |>.RouteApplicableAt framework.controlledSymmetryFalsificationModel := by
  have calibrated :=
    framework.gamma_anisotropy_calibrates_selected_nuclear_polarization
      setup classification calibration
  have asymmetry :=
    framework.beta_record_establishes_time_correlated_directional_asymmetry
      calibrated observation
  have controls :=
    framework.reversal_and_unpolarized_specimens_exclude_selected_artifacts
      asymmetry controlObservations artifactExclusion
  have parityResult :=
    framework.controlled_asymmetry_establishes_beta_decay_parity_violation
      controls prediction interpretation
  have paradigmResult :=
    framework.established_parity_result_realizes_controlled_symmetry_falsification
      prediction parityResult
  exact
    framework.toControlledSymmetryFalsificationContext
      |>.setup_detection_and_calculations_make_route_applicable
        framework.controlled_symmetry_falsification_model_retains_wu_semantics
        (framework.wu_inputs_realize_selected_controlled_symmetry_test_setup
          setup).2
        paradigmResult.1
        (fun _sharedSetup invariant => paradigmResult.2.1.2.2.2 invariant)
        (fun _detection => paradigmResult.2.2.1)

/--
The raw cobalt setup, calibration, asymmetry, controls, prediction, and
interpretation ordinarily explain the controlled parity failure without
retaining paper provenance or using either terminal result.
-/
theorem
    wu_source_inputs_realize_structural_controlled_symmetry_falsification
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (classification : framework.DecayClassificationCalculation)
    (calibration : framework.GammaPolarizationCalibrationCalculation)
    (observation : framework.BetaAsymmetryObservationCalculation)
    (controlObservations : framework.ControlObservationCalculation)
    (artifactExclusion : framework.ArtifactExclusionCalculation)
    (prediction : framework.ParityConservationPredictionCalculation)
    (interpretation : framework.ParityViolationInterpretationCalculation) :
    framework.toControlledSymmetryFalsificationContext
      |>.DirectStructuralControlledSymmetryFalsificationExplanationAt
        framework.controlledSymmetryFalsificationModel := by
  exact
    framework.toControlledSymmetryFalsificationContext
      |>.applicable_route_realizes_structural_controlled_symmetry_falsification
        framework.controlledSymmetryFalsificationModel
        (framework.wu_source_inputs_make_shared_controlled_symmetry_route_applicable
          setup classification calibration observation controlObservations
            artifactExclusion prediction interpretation)

/--
The original cobalt source route source-sensitively explains the controlled
parity failure without using either the paper-level or shared terminal result.
-/
theorem
    wu_source_inputs_realize_source_structural_controlled_symmetry_falsification
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (classification : framework.DecayClassificationCalculation)
    (calibration : framework.GammaPolarizationCalibrationCalculation)
    (observation : framework.BetaAsymmetryObservationCalculation)
    (controlObservations : framework.ControlObservationCalculation)
    (artifactExclusion : framework.ArtifactExclusionCalculation)
    (prediction : framework.ParityConservationPredictionCalculation)
    (interpretation : framework.ParityViolationInterpretationCalculation) :
    framework.toControlledSymmetryFalsificationContext
      |>.DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
        framework.controlledSymmetryFalsificationModel
        .orientedCobaltBetaAsymmetry
        framework.wuParityFalsificationDerivationObtains := by
  exact
    framework.toControlledSymmetryFalsificationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_controlled_symmetry_falsification
        framework.controlledSymmetryFalsificationModel
        WuParityFalsificationDerivation.orientedCobaltBetaAsymmetry
        framework.wuParityFalsificationDerivationObtains
        ⟨setup, classification, calibration, observation, controlObservations,
          artifactExclusion, prediction, interpretation⟩
        (framework.wu_source_inputs_make_shared_controlled_symmetry_route_applicable
          setup classification calibration observation controlObservations
            artifactExclusion prediction interpretation)

/-
Primary source: Physical Review 105 (1957), pp. 1413-1415. The gamma
anisotropy calibrates cobalt polarization, the beta record and three control
families establish the directional asymmetry, and parity maps the selected
parallel configuration to the antiparallel one while an invariant weak law
would equate their count rates.
-/
theorem wu_route_realizes_shared_controlled_symmetry_falsification
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.EstablishedParityViolation) :
    framework.toControlledSymmetryFalsificationContext
      |>.EstablishedControlledSymmetryFalsificationAt
        framework.controlledSymmetryFalsificationModel := by
  have paradigmResult :=
    framework.established_parity_result_realizes_controlled_symmetry_falsification
      prediction result
  apply
    framework.toControlledSymmetryFalsificationContext
      |>.applicable_route_establishes_controlled_symmetry_falsification
  apply
    framework.toControlledSymmetryFalsificationContext
      |>.setup_detection_and_calculations_make_route_applicable
  · exact framework.controlled_symmetry_falsification_model_retains_wu_semantics
  · exact
      (framework.wu_inputs_realize_selected_controlled_symmetry_test_setup
        setup).2
  · exact paradigmResult.1
  · intro _sharedSetup invariant
    exact paradigmResult.2.1.2.2.2 invariant
  · intro _detection
    exact paradigmResult.2.2.1

theorem wu_route_exhibits_nonvacuous_controlled_symmetry_falsification
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.EstablishedParityViolation) :
    framework.controlledSymmetryFalsificationModel
      |>.NonvacuousControlledSymmetryFalsificationAt :=
  framework.toControlledSymmetryFalsificationContext
    |>.established_falsification_exhibits_nonvacuous_symmetry_breaking
      (framework.wu_route_realizes_shared_controlled_symmetry_falsification
        setup prediction result)

def toControlledSymmetryFalsificationInterpretation
    (framework : WuExperimentFramework T) :
    ControlledSymmetryFalsificationInterpretation
      WuTheory WuWorld T.Sample T.Record WuExperimentalControl T.Record T.Value
        WuControlResult WuArtifactAlternative T.Decay T.Transformation T.Law
          T.AngularConfiguration T.Distribution T.CountRate T.Regime where
  theoryUsesFalsificationModel := fun theory model =>
    theory = .weakBetaDecay /\
      model = framework.controlledSymmetryFalsificationModel /\
        framework.theoryUsesModel .orientedCobaltExperiment theory
  falsificationModelRepresentsWorld := fun model world =>
    world = .selectedCobalt60Decay /\
      model = framework.controlledSymmetryFalsificationModel /\
        framework.modelRepresentsWorld
          .orientedCobaltExperiment world framework.experimentalRegime
  theoryClaim := fun _ model claim =>
    framework.toControlledSymmetryFalsificationContext
      |>.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toControlledSymmetryFalsificationContext
      |>.ClaimHoldsAt model claim

theorem wu_controlled_symmetry_model_inputs_establish_grounding
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (theoryUse :
      framework.theoryUsesModel .orientedCobaltExperiment .weakBetaDecay)
    (worldRepresentation :
      framework.modelRepresentsWorld .orientedCobaltExperiment
        .selectedCobalt60Decay framework.experimentalRegime) :
    framework.toControlledSymmetryFalsificationContext
      |>.TheoryModelGroundingAt
        framework.toControlledSymmetryFalsificationInterpretation
          .weakBetaDecay .selectedCobalt60Decay
            framework.controlledSymmetryFalsificationModel := by
  apply
    framework.toControlledSymmetryFalsificationContext
      |>.theory_model_inputs_establish_grounding
        framework.toControlledSymmetryFalsificationInterpretation
  · exact framework.wu_inputs_realize_selected_controlled_symmetry_test_setup setup
  · exact ⟨rfl, rfl, theoryUse⟩
  · exact ⟨rfl, rfl, worldRepresentation⟩
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem wu_route_establishes_grounded_shared_controlled_symmetry_falsification
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (prediction : framework.ParityConservationPredictionCalculation)
    (result : framework.EstablishedParityViolation)
    (theoryUse :
      framework.theoryUsesModel .orientedCobaltExperiment .weakBetaDecay)
    (worldRepresentation :
      framework.modelRepresentsWorld .orientedCobaltExperiment
        .selectedCobalt60Decay framework.experimentalRegime) :
    framework.toControlledSymmetryFalsificationContext
      |>.TheoryModelGroundedControlledSymmetryFalsificationAt
        framework.toControlledSymmetryFalsificationInterpretation
          .weakBetaDecay .selectedCobalt60Decay
            framework.controlledSymmetryFalsificationModel :=
  framework.toControlledSymmetryFalsificationContext
    |>.established_falsification_and_grounding_establish_grounded_result
      (framework.wu_route_realizes_shared_controlled_symmetry_falsification
        setup prediction result)
      (framework.wu_controlled_symmetry_model_inputs_establish_grounding
        setup theoryUse worldRepresentation)

theorem grounded_wu_falsification_transfers_every_shared_claim
    (framework : WuExperimentFramework T)
    (grounded :
      framework.toControlledSymmetryFalsificationContext
        |>.TheoryModelGroundedControlledSymmetryFalsificationAt
          framework.toControlledSymmetryFalsificationInterpretation
            WuTheory.weakBetaDecay WuWorld.selectedCobalt60Decay
              framework.controlledSymmetryFalsificationModel) :
    forall claim,
      (framework.toControlledSymmetryFalsificationContext
        |>.toTheoryModelContext
          framework.toControlledSymmetryFalsificationInterpretation
        |>.theoryEntails
          (ControlledSymmetryFalsificationContext.theoryAt
            WuTheory.weakBetaDecay
              framework.controlledSymmetryFalsificationModel)
          claim ()) /\
        (framework.toControlledSymmetryFalsificationContext
          |>.toTheoryModelContext
            framework.toControlledSymmetryFalsificationInterpretation
          |>.trueIn
            (ControlledSymmetryFalsificationContext.worldAt
              WuWorld.selectedCobalt60Decay
                framework.controlledSymmetryFalsificationModel)
            claim ()) :=
  framework.toControlledSymmetryFalsificationContext
    |>.grounded_falsification_transfers_every_shared_claim grounded

noncomputable def alphaRoughLowerValue : Real := 2 / 5

noncomputable def velocityRatioValue : Real := 3 / 5

noncomputable def polarizationRatioValue : Real := 3 / 5

noncomputable def betaRoughLowerValue : Real := 7 / 10

/--
Physical Review 105 (1957), p. 1414: the rough-coefficient paragraph prints
the relation `alpha = beta <I_z>/I`. The nearby `0.4`, `0.6`, and `0.7`
remain approximation predicates below rather than exact rational equalities;
this proposition retains only the exact relation among the represented
coefficient and polarization quantities, together with the nonzero positive
polarization used by the paper's lower-limit inference.
-/
def PrintedAsymmetryParameterFormula
    (framework : WuExperimentFramework T) : Prop :=
  0 < framework.ratioRealValueAt framework.polarizationRatio ∧
    framework.coefficientRealValueAt framework.alphaCoefficient =
      framework.coefficientRealValueAt framework.betaCoefficient *
        framework.ratioRealValueAt framework.polarizationRatio

/-- The positive quoted values are magnitudes; both signed coefficients are negative. -/
def SignedAsymmetryCoefficientResult
    (framework : WuExperimentFramework T) : Prop :=
  framework.coefficientRealValueAt framework.alphaCoefficient < 0 ∧
    framework.coefficientRealValueAt framework.betaCoefficient < 0 ∧
      0 < framework.ratioRealValueAt framework.polarizationRatio ∧
        framework.coefficientRealValueAt framework.alphaCoefficient =
            framework.coefficientRealValueAt framework.betaCoefficient *
              framework.ratioRealValueAt framework.polarizationRatio ∧
          |framework.coefficientRealValueAt framework.alphaCoefficient| =
            |framework.coefficientRealValueAt framework.betaCoefficient| *
              framework.ratioRealValueAt framework.polarizationRatio

theorem negative_alpha_and_positive_polarization_force_negative_signed_beta
    (framework : WuExperimentFramework T)
    (asymmetry : framework.EstablishedBetaAsymmetry)
    (formula : framework.PrintedAsymmetryParameterFormula) :
    framework.SignedAsymmetryCoefficientResult := by
  have alphaNegative :
      framework.coefficientRealValueAt framework.alphaCoefficient < 0 :=
    asymmetry.2.2.2.2.1
  have polarizationPositive := formula.1
  have alphaFormula := formula.2
  have betaNegative :
      framework.coefficientRealValueAt framework.betaCoefficient < 0 := by
    have productNegative :
        framework.coefficientRealValueAt framework.betaCoefficient *
            framework.ratioRealValueAt framework.polarizationRatio < 0 := by
      rw [← alphaFormula]
      exact alphaNegative
    exact
      ((mul_neg_iff.mp productNegative).resolve_left
        (fun signs => (not_lt_of_gt polarizationPositive) signs.2)).1
  refine ⟨alphaNegative, betaNegative, polarizationPositive, alphaFormula, ?_⟩
  rw [abs_of_neg alphaNegative, abs_of_neg betaNegative, alphaFormula]
  rw [neg_mul]

/-- The paper's positive `0.4` and `0.7` are not signed coefficient values. -/
theorem signed_coefficients_cannot_equal_positive_reported_magnitudes
    (framework : WuExperimentFramework T)
    (signed : framework.SignedAsymmetryCoefficientResult) :
    framework.coefficientRealValueAt framework.alphaCoefficient ≠
        alphaRoughLowerValue ∧
      framework.coefficientRealValueAt framework.betaCoefficient ≠
        betaRoughLowerValue := by
  constructor
  · intro reportedAsSigned
    have incompatible := signed.1
    rw [reportedAsSigned] at incompatible
    norm_num [alphaRoughLowerValue] at incompatible
  · intro reportedAsSigned
    have incompatible := signed.2.1
    rw [reportedAsSigned] at incompatible
    norm_num [betaRoughLowerValue] at incompatible

def ParameterEstimateResult (framework : WuExperimentFramework T) : Prop :=
  framework.backscatteringCorrectionAppliedAt
      framework.correctionSuite framework.betaAsymmetryRecord
        framework.experimentalRegime ∧
    framework.coefficientApproximatelyAt
        framework.alphaCoefficient alphaRoughLowerValue
          framework.experimentalRegime ∧
      framework.ratioApproximatelyAt
          framework.velocityRatio velocityRatioValue
            framework.experimentalRegime ∧
        framework.ratioApproximatelyAt
            framework.polarizationRatio polarizationRatioValue
              framework.experimentalRegime ∧
          framework.asymmetryParameterRelationAt
              framework.alphaCoefficient framework.betaCoefficient
                framework.polarizationRatio framework.experimentalRegime ∧
            framework.PrintedAsymmetryParameterFormula ∧
              framework.coefficientApproximatelyAt
                framework.betaCoefficient betaRoughLowerValue
                  framework.experimentalRegime

def AsymmetryParameterCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedBetaAsymmetry ->
    framework.ParameterEstimateResult

theorem asymmetry_parameter_calculation_retains_printed_formula
    (framework : WuExperimentFramework T)
    (asymmetry : framework.EstablishedBetaAsymmetry)
    (calculation : framework.AsymmetryParameterCalculation) :
    framework.PrintedAsymmetryParameterFormula := by
  rcases calculation asymmetry with
    ⟨_backscattering, _alpha, _velocity, _polarization, _relation,
      formula, _beta⟩
  exact formula

def ParameterPrecisionScope (framework : WuExperimentFramework T) : Prop :=
  framework.supplementaryCorrectionExperimentsRequiredAt
      framework.correctionSuite framework.alphaCoefficient
        framework.experimentalRegime ∧
    ¬framework.exactCoefficientEstablishedAt
      framework.alphaCoefficient framework.experimentalRegime

def ParameterPrecisionAssessment
    (framework : WuExperimentFramework T) : Prop :=
  framework.ParameterEstimateResult ->
    framework.ParameterPrecisionScope

def EstablishedParameterEstimate
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedBetaAsymmetry ∧
    framework.ParameterEstimateResult ∧
      framework.SignedAsymmetryCoefficientResult ∧
        framework.ParameterPrecisionScope

theorem rough_alpha_and_beta_estimates_retain_missing_exact_evaluation
    (framework : WuExperimentFramework T)
    (asymmetry : framework.EstablishedBetaAsymmetry)
    (calculation : framework.AsymmetryParameterCalculation)
    (printedFormula : framework.PrintedAsymmetryParameterFormula)
    (signed : framework.SignedAsymmetryCoefficientResult)
    (scope : framework.ParameterPrecisionAssessment) :
    framework.EstablishedParameterEstimate := by
  rcases calculation asymmetry with
    ⟨backscattering, alpha, velocity, polarization, relation,
      _calculationFormula, beta⟩
  have estimate : framework.ParameterEstimateResult :=
    ⟨backscattering, alpha, velocity, polarization, relation,
      printedFormula, beta⟩
  exact ⟨asymmetry, estimate, signed, scope estimate⟩

theorem rough_parameter_result_does_not_claim_exact_alpha
    (framework : WuExperimentFramework T)
    (result : framework.EstablishedParameterEstimate) :
    framework.coefficientApproximatelyAt
        framework.alphaCoefficient alphaRoughLowerValue
          framework.experimentalRegime ∧
      framework.coefficientApproximatelyAt
          framework.betaCoefficient betaRoughLowerValue
            framework.experimentalRegime ∧
        ¬framework.exactCoefficientEstablishedAt
          framework.alphaCoefficient framework.experimentalRegime := by
  rcases result with ⟨_asymmetry, estimate, _signed, precision⟩
  rcases estimate with
    ⟨_backscattering, alpha, _velocity, _polarization, _relation,
      _formula, beta⟩
  exact ⟨alpha, beta, precision.2⟩

def ImportedChargeConjugationInputs
    (framework : WuExperimentFramework T) : Prop :=
  framework.helium6RecoilConstraintImportedAt framework.experimentalRegime ∧
    framework.leeOehmeYangComparisonImportedAt framework.experimentalRegime

def TensorCouplingSignCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedParityViolation ->
    framework.tensorCouplingSignsOppositeAt
      framework.gamowTellerInteraction framework.experimentalRegime

/-- Opposite tensor couplings are physically distinct nonzero signed values. -/
theorem tensor_coupling_calculation_derives_opposite_real_signs
    (framework : WuExperimentFramework T)
    (parity : framework.EstablishedParityViolation)
    (calculation : framework.TensorCouplingSignCalculation) :
    (0 < framework.parityConservingTensorCouplingValueAt
          framework.gamowTellerInteraction ∧
        framework.parityViolatingTensorCouplingValueAt
          framework.gamowTellerInteraction < 0) ∨
      (framework.parityConservingTensorCouplingValueAt
          framework.gamowTellerInteraction < 0 ∧
        0 < framework.parityViolatingTensorCouplingValueAt
          framework.gamowTellerInteraction) := by
  exact mul_neg_iff.mp (calculation parity)

def ChargeConjugationCalculation
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedParityViolation ->
    framework.tensorCouplingSignsOppositeAt
        framework.gamowTellerInteraction framework.experimentalRegime ->
      framework.ImportedChargeConjugationInputs ->
        framework.chargeConjugationViolatedAt
          framework.cobalt60BetaDecay framework.experimentalRegime

def OpenExperimentalScope (framework : WuExperimentFramework T) : Prop :=
  framework.momentumDependenceCanTestTimeReversalAt
      framework.betaCoefficient framework.experimentalRegime ∧
    framework.timeReversalStudyDeferredAt
        framework.cobalt60BetaDecay framework.experimentalRegime ∧
      ¬framework.timeReversalEstablishedAt
          framework.cobalt60BetaDecay framework.experimentalRegime ∧
        framework.rigorousFollowupChecksInitiatedAt
            framework.experimentalRegime ∧
          ¬framework.rigorousFollowupChecksCompletedAt
            framework.experimentalRegime

def ExperimentalScopeAssessment
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedParityViolation ->
    framework.OpenExperimentalScope

def EstablishedDiscreteSymmetryScope
    (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedParityViolation ∧
    framework.tensorCouplingSignsOppositeAt
        framework.gamowTellerInteraction framework.experimentalRegime ∧
      framework.ImportedChargeConjugationInputs ∧
        framework.chargeConjugationViolatedAt
            framework.cobalt60BetaDecay framework.experimentalRegime ∧
          framework.OpenExperimentalScope

theorem imported_comparison_establishes_charge_conjugation_but_not_time_reversal
    (framework : WuExperimentFramework T)
    (parity : framework.EstablishedParityViolation)
    (couplings : framework.TensorCouplingSignCalculation)
    (imported : framework.ImportedChargeConjugationInputs)
    (charge : framework.ChargeConjugationCalculation)
    (scope : framework.ExperimentalScopeAssessment) :
    framework.EstablishedDiscreteSymmetryScope := by
  have couplingSigns := couplings parity
  exact
    ⟨parity, couplingSigns, imported, charge parity couplingSigns imported,
      scope parity⟩

def toEstablishmentStatusContext
    (framework : WuExperimentFramework T) :
    EstablishmentStatusContext WuStatusClaim T.Regime where
  establishedAt := fun claim regime =>
    match claim with
    | .parityViolation =>
        framework.weakDecayParityViolatedAt framework.cobalt60BetaDecay regime
    | .exactAlpha =>
        framework.exactCoefficientEstablishedAt framework.alphaCoefficient regime
    | .chargeConjugationViolation =>
        framework.chargeConjugationViolatedAt framework.cobalt60BetaDecay regime
    | .timeReversalDecision =>
        framework.timeReversalEstablishedAt framework.cobalt60BetaDecay regime
    | .rigorousFollowupControls =>
        framework.rigorousFollowupChecksCompletedAt regime

theorem parity_violation_is_established_while_precision_remains_open
    (framework : WuExperimentFramework T)
    (parity : framework.EstablishedParityViolation)
    (parameters : framework.EstablishedParameterEstimate) :
    framework.toEstablishmentStatusContext.establishedAt
        .parityViolation framework.experimentalRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .exactAlpha framework.experimentalRegime :=
  ⟨parity.2.2.2, parameters.2.2.2.2⟩

theorem charge_conjugation_is_conditional_and_time_reversal_remains_open
    (framework : WuExperimentFramework T)
    (scope : framework.EstablishedDiscreteSymmetryScope) :
    framework.ImportedChargeConjugationInputs ∧
      framework.toEstablishmentStatusContext.establishedAt
          .chargeConjugationViolation framework.experimentalRegime ∧
        ¬framework.toEstablishmentStatusContext.establishedAt
          .timeReversalDecision framework.experimentalRegime ∧
          ¬framework.toEstablishmentStatusContext.establishedAt
            .rigorousFollowupControls framework.experimentalRegime := by
  rcases scope with
    ⟨_parity, _couplings, imported, charge, openScope⟩
  rcases openScope with
    ⟨_testable, _deferred, timeOpen, _initiated, controlsOpen⟩
  exact ⟨imported, charge, timeOpen, controlsOpen⟩

def CompletePaperResult (framework : WuExperimentFramework T) : Prop :=
  framework.EstablishedExperimentAndDecaySetup ∧
    framework.EstablishedPolarizationCalibration ∧
      framework.EstablishedBetaAsymmetry ∧
        framework.EstablishedArtifactControls ∧
          framework.EstablishedParityViolation ∧
            framework.EstablishedParameterEstimate ∧
              framework.EstablishedDiscreteSymmetryScope

theorem paper_routes_establish_controlled_parity_violation_with_open_scope
    (framework : WuExperimentFramework T)
    (setup : framework.ExperimentAndDecaySetup)
    (classification : framework.DecayClassificationCalculation)
    (calibration : framework.GammaPolarizationCalibrationCalculation)
    (observation : framework.BetaAsymmetryObservationCalculation)
    (controlObservations : framework.ControlObservationCalculation)
    (artifactExclusion : framework.ArtifactExclusionCalculation)
    (parityPrediction : framework.ParityConservationPredictionCalculation)
    (parityInterpretation : framework.ParityViolationInterpretationCalculation)
    (parameterCalculation : framework.AsymmetryParameterCalculation)
    (parameterScope : framework.ParameterPrecisionAssessment)
    (couplingCalculation : framework.TensorCouplingSignCalculation)
    (chargeInputs : framework.ImportedChargeConjugationInputs)
    (chargeCalculation : framework.ChargeConjugationCalculation)
    (experimentalScope : framework.ExperimentalScopeAssessment) :
    framework.CompletePaperResult := by
  have establishedSetup :=
    framework.selected_decay_and_test_setup_are_established
      setup classification
  have calibrated :=
    framework.gamma_anisotropy_calibrates_selected_nuclear_polarization
      setup classification calibration
  have asymmetry :=
    framework.beta_record_establishes_time_correlated_directional_asymmetry
      calibrated observation
  have controls :=
    framework.reversal_and_unpolarized_specimens_exclude_selected_artifacts
      asymmetry controlObservations artifactExclusion
  have parity :=
    framework.controlled_asymmetry_establishes_beta_decay_parity_violation
      controls parityPrediction parityInterpretation
  have parameters :=
    framework.rough_alpha_and_beta_estimates_retain_missing_exact_evaluation
      asymmetry parameterCalculation
        (framework.asymmetry_parameter_calculation_retains_printed_formula
          asymmetry parameterCalculation)
        (framework.negative_alpha_and_positive_polarization_force_negative_signed_beta
          asymmetry
            (framework.asymmetry_parameter_calculation_retains_printed_formula
              asymmetry parameterCalculation))
        parameterScope
  have discrete :=
    framework
      |>.imported_comparison_establishes_charge_conjugation_but_not_time_reversal
        parity couplingCalculation chargeInputs chargeCalculation
          experimentalScope
  exact
    ⟨establishedSetup, calibrated, asymmetry, controls, parity, parameters,
      discrete⟩

theorem complete_result_retains_established_parity_and_open_obligations
    (framework : WuExperimentFramework T)
    (result : framework.CompletePaperResult) :
    framework.weakDecayParityViolatedAt
        framework.cobalt60BetaDecay framework.experimentalRegime ∧
      ¬framework.exactCoefficientEstablishedAt
          framework.alphaCoefficient framework.experimentalRegime ∧
        ¬framework.timeReversalEstablishedAt
            framework.cobalt60BetaDecay framework.experimentalRegime ∧
          ¬framework.rigorousFollowupChecksCompletedAt
            framework.experimentalRegime := by
  rcases result with
    ⟨_setup, _calibration, _asymmetry, _controls, parity, parameters,
      discrete⟩
  rcases parity with
    ⟨_parityControls, _notInvariant, _explicitBreaking, parityViolation⟩
  rcases parameters with ⟨_parameterAsymmetry, _estimate, _signed, precision⟩
  rcases precision with ⟨_correctionsRequired, exactOpen⟩
  rcases discrete with
    ⟨_discreteParity, _couplings, _imported, _charge, openScope⟩
  rcases openScope with
    ⟨_testable, _deferred, timeOpen, _initiated, controlsOpen⟩
  exact ⟨parityViolation, exactOpen, timeOpen, controlsOpen⟩

def claimSemantics
    (framework : WuExperimentFramework T) : WuClaim -> Prop
  | .selectedDecayAndTest => framework.EstablishedExperimentAndDecaySetup
  | .polarizationCalibrated => framework.EstablishedPolarizationCalibration
  | .betaAsymmetryObserved => framework.EstablishedBetaAsymmetry
  | .selectedArtifactsExcluded => framework.EstablishedArtifactControls
  | .parityViolated =>
      framework.weakDecayParityViolatedAt
        framework.cobalt60BetaDecay framework.experimentalRegime
  | .alphaRoughlyBounded =>
      framework.coefficientApproximatelyAt
        framework.alphaCoefficient alphaRoughLowerValue
          framework.experimentalRegime
  | .betaRoughlyBounded =>
      framework.coefficientApproximatelyAt
        framework.betaCoefficient betaRoughLowerValue
          framework.experimentalRegime
  | .exactAlphaOpen =>
      framework.supplementaryCorrectionExperimentsRequiredAt
          framework.correctionSuite framework.alphaCoefficient
            framework.experimentalRegime ∧
        ¬framework.exactCoefficientEstablishedAt
          framework.alphaCoefficient framework.experimentalRegime
  | .tensorCouplingSignsOpposite =>
      framework.tensorCouplingSignsOppositeAt
        framework.gamowTellerInteraction framework.experimentalRegime
  | .chargeConjugationViolated =>
      framework.chargeConjugationViolatedAt
        framework.cobalt60BetaDecay framework.experimentalRegime
  | .timeReversalOpen =>
      framework.timeReversalStudyDeferredAt
          framework.cobalt60BetaDecay framework.experimentalRegime ∧
        ¬framework.timeReversalEstablishedAt
          framework.cobalt60BetaDecay framework.experimentalRegime
  | .followupControlsOpen =>
      framework.rigorousFollowupChecksInitiatedAt
          framework.experimentalRegime ∧
        ¬framework.rigorousFollowupChecksCompletedAt
          framework.experimentalRegime

def AllModelClaims (framework : WuExperimentFramework T) : Prop :=
  ∀ claim, framework.claimSemantics claim

def toTheoryModelContext (framework : WuExperimentFramework T) :
    TheoryModelContext WuWorld WuTheory WuModel WuClaim T.Regime where
  modelOf := framework.theoryUsesModel
  represents := framework.modelRepresentsWorld
  modelEntails := fun model claim regime =>
    model = .orientedCobaltExperiment ∧
      regime = framework.experimentalRegime ∧
        framework.claimSemantics claim
  theoryEntails := framework.theoryClaim
  trueIn := framework.physicalClaim

def TheoryModelGrounding (framework : WuExperimentFramework T) : Prop :=
  framework.toTheoryModelContext.modelOf
      .orientedCobaltExperiment .weakBetaDecay ∧
    framework.toTheoryModelContext.represents
        .orientedCobaltExperiment .selectedCobalt60Decay
          framework.experimentalRegime ∧
      framework.toTheoryModelContext.ModelConclusionsTransferToTheory
          .orientedCobaltExperiment .weakBetaDecay
            framework.experimentalRegime ∧
        framework.toTheoryModelContext.ModelConclusionsAreWorldSound
          .orientedCobaltExperiment .selectedCobalt60Decay
            framework.experimentalRegime

theorem complete_result_realizes_every_model_claim
    (framework : WuExperimentFramework T)
    (result : framework.CompletePaperResult) :
    framework.AllModelClaims := by
  rcases result with
    ⟨setup, calibration, asymmetry, controls, parity, parameters, discrete⟩
  rcases parameters with ⟨_parameterAsymmetry, estimate, _signed, precision⟩
  rcases estimate with
    ⟨_backscattering, alpha, _velocity, _polarization, _relation,
      _formula, beta⟩
  rcases discrete with
    ⟨_discreteParity, couplingSigns, _imported, charge, openScope⟩
  rcases openScope with
    ⟨_testable, deferred, timeOpen, followupInitiated, followupOpen⟩
  intro claim
  cases claim with
  | selectedDecayAndTest => exact setup
  | polarizationCalibrated => exact calibration
  | betaAsymmetryObserved => exact asymmetry
  | selectedArtifactsExcluded => exact controls
  | parityViolated => exact parity.2.2.2
  | alphaRoughlyBounded => exact alpha
  | betaRoughlyBounded => exact beta
  | exactAlphaOpen => exact precision
  | tensorCouplingSignsOpposite => exact couplingSigns
  | chargeConjugationViolated => exact charge
  | timeReversalOpen => exact ⟨deferred, timeOpen⟩
  | followupControlsOpen => exact ⟨followupInitiated, followupOpen⟩

def GroundedCompleteAssessment (framework : WuExperimentFramework T) : Prop :=
  framework.CompletePaperResult ∧
    framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_assessment
    (framework : WuExperimentFramework T)
    (result : framework.CompletePaperResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteAssessment :=
  ⟨result, grounding⟩

theorem grounded_assessment_transfers_every_claim_to_theory_and_world
    (framework : WuExperimentFramework T)
    (grounded : framework.GroundedCompleteAssessment) :
    ∀ claim,
      framework.toTheoryModelContext.theoryEntails
          .weakBetaDecay claim framework.experimentalRegime ∧
        framework.toTheoryModelContext.trueIn
          .selectedCobalt60Decay claim framework.experimentalRegime := by
  intro claim
  have allClaims :=
    framework.complete_result_realizes_every_model_claim grounded.1
  have modelClaim :
      framework.toTheoryModelContext.modelEntails
        .orientedCobaltExperiment claim framework.experimentalRegime :=
    ⟨rfl, rfl, allClaims claim⟩
  exact
    ⟨grounded.2.2.2.1.2 claim modelClaim,
      grounded.2.2.2.2.2 claim modelClaim⟩

namespace Countermodels

structure ReducedNuclearTransitionReadout where
  initialSpinTwice : Nat
  finalSpinTwice : Nat
  initialIntrinsicParity : Int
  finalIntrinsicParity : Int
  leptonOrbitalMomentum : Nat
  forwardBetaRate : Real
  reflectedBetaRate : Real

def NuclearSpinChangesByOne
    (readout : ReducedNuclearTransitionReadout) : Prop :=
  readout.initialSpinTwice = readout.finalSpinTwice + 2

def NuclearStateParityUnchanged
    (readout : ReducedNuclearTransitionReadout) : Prop :=
  readout.initialIntrinsicParity = readout.finalIntrinsicParity

def AllowedBetaTransition
    (readout : ReducedNuclearTransitionReadout) : Prop :=
  readout.leptonOrbitalMomentum = 0

def GamowTellerClassification
    (readout : ReducedNuclearTransitionReadout) : Prop :=
  NuclearSpinChangesByOne readout ∧
    NuclearStateParityUnchanged readout ∧ AllowedBetaTransition readout

def WeakLawParityInvariant
    (readout : ReducedNuclearTransitionReadout) : Prop :=
  readout.forwardBetaRate = readout.reflectedBetaRate

def allowedAsymmetricTransition : ReducedNuclearTransitionReadout where
  initialSpinTwice := 10
  finalSpinTwice := 8
  initialIntrinsicParity := 1
  finalIntrinsicParity := 1
  leptonOrbitalMomentum := 0
  forwardBetaRate := 2
  reflectedBetaRate := 1

theorem unchanged_nuclear_state_parity_does_not_imply_weak_law_parity :
    NuclearStateParityUnchanged allowedAsymmetricTransition ∧
      AllowedBetaTransition allowedAsymmetricTransition ∧
        ¬WeakLawParityInvariant allowedAsymmetricTransition := by
  norm_num [NuclearStateParityUnchanged, AllowedBetaTransition,
    WeakLawParityInvariant, allowedAsymmetricTransition]

def forbiddenTransitionWithSameNuclearData :
    ReducedNuclearTransitionReadout where
  initialSpinTwice := 10
  finalSpinTwice := 8
  initialIntrinsicParity := 1
  finalIntrinsicParity := 1
  leptonOrbitalMomentum := 1
  forwardBetaRate := 1
  reflectedBetaRate := 1

theorem
    spin_change_and_nuclear_parity_do_not_supply_allowed_gamow_teller_classification :
    NuclearSpinChangesByOne forbiddenTransitionWithSameNuclearData ∧
      NuclearStateParityUnchanged forbiddenTransitionWithSameNuclearData ∧
        ¬AllowedBetaTransition forbiddenTransitionWithSameNuclearData ∧
          ¬GamowTellerClassification
            forbiddenTransitionWithSameNuclearData := by
  norm_num [NuclearSpinChangesByOne, NuclearStateParityUnchanged,
    AllowedBetaTransition, GamowTellerClassification,
    forbiddenTransitionWithSameNuclearData]

structure ReducedDirectionalReadout where
  forwardRate : Real
  reflectedRate : Real
  initialSpinProjection : Real
  reflectedSpinProjection : Real
  initialMomentumProjection : Real
  reflectedMomentumProjection : Real
  residualArtifactRate : Real

def DirectionalAsymmetryObserved
    (readout : ReducedDirectionalReadout) : Prop :=
  0 < readout.forwardRate ∧ 0 < readout.reflectedRate ∧
    readout.forwardRate ≠ readout.reflectedRate

def ControlledPhysicalReflection
    (readout : ReducedDirectionalReadout) : Prop :=
  readout.reflectedSpinProjection = readout.initialSpinProjection ∧
    readout.reflectedMomentumProjection =
        -readout.initialMomentumProjection ∧
      readout.residualArtifactRate = 0

def ControlledWeakLawBreaking
    (readout : ReducedDirectionalReadout) : Prop :=
  DirectionalAsymmetryObserved readout ∧ ControlledPhysicalReflection readout

def nonphysicalDirectionalAsymmetry : ReducedDirectionalReadout where
  forwardRate := 2
  reflectedRate := 1
  initialSpinProjection := 1
  reflectedSpinProjection := 1
  initialMomentumProjection := 1
  reflectedMomentumProjection := 1
  residualArtifactRate := 0

theorem directional_asymmetry_without_physical_classification_does_not_break_law :
    DirectionalAsymmetryObserved nonphysicalDirectionalAsymmetry ∧
      ¬ControlledWeakLawBreaking nonphysicalDirectionalAsymmetry := by
  norm_num [DirectionalAsymmetryObserved, ControlledWeakLawBreaking,
    ControlledPhysicalReflection, nonphysicalDirectionalAsymmetry]

structure ReducedCalibrationReadout where
  equatorialGammaCounts : Nat
  polarGammaCounts : Nat
  inferredPolarization : Real
  betaExposureMinutes : Real
  forwardBetaCounts : Nat
  reflectedBetaCounts : Nat

def GammaAnisotropyCalibratesPolarization
    (readout : ReducedCalibrationReadout) : Prop :=
  0 < readout.equatorialGammaCounts ∧ 0 < readout.polarGammaCounts ∧
    readout.equatorialGammaCounts ≠ readout.polarGammaCounts ∧
      0 < readout.inferredPolarization

def BetaMeasurementPerformed
    (readout : ReducedCalibrationReadout) : Prop :=
  0 < readout.betaExposureMinutes ∧
    0 < readout.forwardBetaCounts + readout.reflectedBetaCounts

noncomputable def gammaCalibratedWithoutBetaRun : ReducedCalibrationReadout where
  equatorialGammaCounts := 120
  polarGammaCounts := 80
  inferredPolarization := 3 / 5
  betaExposureMinutes := 0
  forwardBetaCounts := 0
  reflectedBetaCounts := 0

theorem gamma_calibration_does_not_supply_a_beta_measurement :
    GammaAnisotropyCalibratesPolarization gammaCalibratedWithoutBetaRun ∧
      ¬BetaMeasurementPerformed gammaCalibratedWithoutBetaRun := by
  norm_num [GammaAnisotropyCalibratesPolarization, BetaMeasurementPerformed,
    gammaCalibratedWithoutBetaRun]

structure ReducedFieldControlReadout where
  intrinsicAsymmetry : Real
  remanentContribution : Real
  fieldUpAsymmetry : Real
  fieldDownAsymmetry : Real
  transverseFieldContribution : Real
  internalPathContribution : Real

def ReversalReadoutIsConsistent
    (readout : ReducedFieldControlReadout) : Prop :=
  readout.fieldUpAsymmetry =
      readout.intrinsicAsymmetry + readout.remanentContribution ∧
    readout.fieldDownAsymmetry =
      readout.intrinsicAsymmetry - readout.remanentContribution

def FieldReversalLeavesAsymmetryUnchanged
    (readout : ReducedFieldControlReadout) : Prop :=
  readout.fieldUpAsymmetry = readout.fieldDownAsymmetry ∧
    readout.fieldUpAsymmetry ≠ 0

def RemanenceIsExcluded
    (readout : ReducedFieldControlReadout) : Prop :=
  readout.remanentContribution = 0

def AllMagneticArtifactsAreExcluded
    (readout : ReducedFieldControlReadout) : Prop :=
  readout.transverseFieldContribution = 0 ∧
    readout.internalPathContribution = 0

noncomputable def reversalStableWithOtherArtifacts :
    ReducedFieldControlReadout where
  intrinsicAsymmetry := 2 / 5
  remanentContribution := 0
  fieldUpAsymmetry := 2 / 5
  fieldDownAsymmetry := 2 / 5
  transverseFieldContribution := 1 / 10
  internalPathContribution := 1 / 10

theorem field_reversal_excludes_remanence_but_not_every_magnetic_artifact :
    ReversalReadoutIsConsistent reversalStableWithOtherArtifacts ∧
      FieldReversalLeavesAsymmetryUnchanged
          reversalStableWithOtherArtifacts ∧
        RemanenceIsExcluded reversalStableWithOtherArtifacts ∧
          ¬AllMagneticArtifactsAreExcluded
            reversalStableWithOtherArtifacts := by
  norm_num [ReversalReadoutIsConsistent,
    FieldReversalLeavesAsymmetryUnchanged, RemanenceIsExcluded,
    AllMagneticArtifactsAreExcluded, reversalStableWithOtherArtifacts]

structure ReducedAsymmetryParameterModel where
  alpha : Real
  beta : Real
  polarization : Real
  speedFraction : Real
  backscatteringFactor : Real

def CorrectedAsymmetryInputs
    (model : ReducedAsymmetryParameterModel) : Prop :=
  model.alpha ≠ 0 ∧ 0 < model.polarization ∧
    0 < model.speedFraction ∧ 0 < model.backscatteringFactor

def realizesPrintedAsymmetryParameterFormula
    (model : ReducedAsymmetryParameterModel) : Prop :=
  0 < model.polarization ∧
    model.alpha = model.beta * model.polarization

noncomputable def wrongAsymmetryParameterFormulaModel :
    ReducedAsymmetryParameterModel where
  alpha := 2 / 5
  beta := 1 / 2
  polarization := 3 / 5
  speedFraction := 3 / 5
  backscatteringFactor := 1

theorem named_asymmetry_parameter_relation_does_not_supply_printed_formula :
    CorrectedAsymmetryInputs wrongAsymmetryParameterFormulaModel ∧
      ¬realizesPrintedAsymmetryParameterFormula
        wrongAsymmetryParameterFormulaModel := by
  norm_num [CorrectedAsymmetryInputs,
    realizesPrintedAsymmetryParameterFormula,
    wrongAsymmetryParameterFormulaModel]

def HasReportedPositiveCoefficientMagnitudes
    (model : ReducedAsymmetryParameterModel) : Prop :=
  abs (abs model.alpha - 2 / 5) < 1 / 10 ∧
    abs (abs model.beta - 7 / 10) < 1 / 10 ∧
      model.polarization = 3 / 5

def HasNegativeDirectionalCoefficientSigns
    (model : ReducedAsymmetryParameterModel) : Prop :=
  model.alpha < 0 ∧ model.beta < 0

noncomputable def positiveMagnitudesWithWrongDirectionalSigns :
    ReducedAsymmetryParameterModel where
  alpha := 2 / 5
  beta := 2 / 3
  polarization := 3 / 5
  speedFraction := 3 / 5
  backscatteringFactor := 1

theorem positive_rough_magnitudes_and_printed_formula_do_not_determine_directional_sign :
    HasReportedPositiveCoefficientMagnitudes
        positiveMagnitudesWithWrongDirectionalSigns ∧
      realizesPrintedAsymmetryParameterFormula
          positiveMagnitudesWithWrongDirectionalSigns ∧
        ¬HasNegativeDirectionalCoefficientSigns
          positiveMagnitudesWithWrongDirectionalSigns := by
  norm_num [HasReportedPositiveCoefficientMagnitudes,
    realizesPrintedAsymmetryParameterFormula,
    HasNegativeDirectionalCoefficientSigns,
    positiveMagnitudesWithWrongDirectionalSigns, abs_of_nonneg]

structure ReducedTensorCouplingSignReadout where
  signedAlpha : Real
  signedBeta : Real
  polarization : Real
  parityConservingCoupling : Real
  parityViolatingCoupling : Real

def HasObservedNegativeAsymmetryCoefficients
    (readout : ReducedTensorCouplingSignReadout) : Prop :=
  readout.signedAlpha < 0 ∧
    readout.signedBeta < 0 ∧
      0 < readout.polarization ∧
        readout.signedAlpha = readout.signedBeta * readout.polarization

def HasOppositeTensorCouplingSigns
    (readout : ReducedTensorCouplingSignReadout) : Prop :=
  readout.parityConservingCoupling * readout.parityViolatingCoupling < 0

noncomputable def negativeCoefficientsWithoutTensorSignInference :
    ReducedTensorCouplingSignReadout where
  signedAlpha := -(2 / 5)
  signedBeta := -(2 / 3)
  polarization := 3 / 5
  parityConservingCoupling := 1
  parityViolatingCoupling := 1

theorem negative_asymmetry_coefficients_do_not_supply_tensor_coupling_sign_bridge :
    HasObservedNegativeAsymmetryCoefficients
        negativeCoefficientsWithoutTensorSignInference ∧
      ¬HasOppositeTensorCouplingSigns
        negativeCoefficientsWithoutTensorSignInference := by
  norm_num [HasObservedNegativeAsymmetryCoefficients,
    HasOppositeTensorCouplingSigns,
    negativeCoefficientsWithoutTensorSignInference]

structure ReducedRoughCoefficientReadout where
  reportedAlpha : Real
  uncertainty : Real

def RoughCoefficientEstimate
    (readout : ReducedRoughCoefficientReadout) : Prop :=
  readout.reportedAlpha = 2 / 5 ∧ 0 < readout.uncertainty

def ExactCoefficientDetermination
    (readout : ReducedRoughCoefficientReadout) : Prop :=
  ∀ value : Real,
    |value - readout.reportedAlpha| <= readout.uncertainty ->
      value = readout.reportedAlpha

noncomputable def roughAlphaWithOpenCorrection :
    ReducedRoughCoefficientReadout where
  reportedAlpha := 2 / 5
  uncertainty := 1 / 10

theorem rough_coefficient_estimate_does_not_supply_exact_determination :
    RoughCoefficientEstimate roughAlphaWithOpenCorrection ∧
      ¬ExactCoefficientDetermination roughAlphaWithOpenCorrection := by
  constructor
  · norm_num [RoughCoefficientEstimate, roughAlphaWithOpenCorrection]
  · intro exact
    have identified := exact (1 / 2) (by
      norm_num [roughAlphaWithOpenCorrection, abs_of_nonneg])
    norm_num [roughAlphaWithOpenCorrection] at identified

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

theorem parity_violation_alone_decides_neither_charge_conjugation_nor_time_reversal :
    ParityViolationObserved parityOnlyReadout ∧
      ¬ChargeConjugationViolationObserved parityOnlyReadout ∧
        ¬TimeReversalViolationObserved parityOnlyReadout := by
  norm_num [ParityViolationObserved, ChargeConjugationViolationObserved,
    TimeReversalViolationObserved, parityOnlyReadout]

structure ReducedFollowupReadout where
  parityForwardRate : Real
  parityReflectedRate : Real
  requiredControlFamilies : Nat
  completedControlFamilies : Nat

def ParityEstablishedBeforeFollowup
    (readout : ReducedFollowupReadout) : Prop :=
  0 < readout.parityForwardRate ∧ 0 < readout.parityReflectedRate ∧
    readout.parityForwardRate ≠ readout.parityReflectedRate

def FollowupControlsInitiated
    (readout : ReducedFollowupReadout) : Prop :=
  0 < readout.completedControlFamilies

def FollowupControlsCompleted
    (readout : ReducedFollowupReadout) : Prop :=
  readout.requiredControlFamilies <= readout.completedControlFamilies

def parityWithIncompleteFollowup : ReducedFollowupReadout where
  parityForwardRate := 2
  parityReflectedRate := 1
  requiredControlFamilies := 3
  completedControlFamilies := 1

theorem established_parity_can_coexist_with_incomplete_followup_controls :
    ParityEstablishedBeforeFollowup parityWithIncompleteFollowup ∧
      FollowupControlsInitiated parityWithIncompleteFollowup ∧
        ¬FollowupControlsCompleted parityWithIncompleteFollowup := by
  norm_num [ParityEstablishedBeforeFollowup, FollowupControlsInitiated,
    FollowupControlsCompleted, parityWithIncompleteFollowup]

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

def ungroundedExperimentalConclusion :
    ReducedExperimentalGroundingReadout where
  modelForwardRate := 2
  modelReflectedRate := 1
  measuredForwardRate := 1
  measuredReflectedRate := 1
  representationResidual := 1

theorem model_level_experimental_conclusion_does_not_transfer_without_grounding :
    ModelPredictsAsymmetry ungroundedExperimentalConclusion ∧
      ¬TheoryTransfersModelPrediction ungroundedExperimentalConclusion ∧
        ¬ExperimentalAsymmetryIsTrue ungroundedExperimentalConclusion := by
  norm_num [ModelPredictsAsymmetry, TheoryTransfersModelPrediction,
    ExperimentalAsymmetryIsTrue, ungroundedExperimentalConclusion]

end Countermodels

end WuExperimentFramework

end PhysicsLogic.Papers.WuEtAl1957
