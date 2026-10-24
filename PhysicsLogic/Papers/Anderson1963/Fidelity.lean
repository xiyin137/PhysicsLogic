import PhysicsLogic.Papers.Anderson1963.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Anderson1963

All original source claims preserve printed plasma response and pole formulas, uncoupled Goldstone support, long-range Coulomb conversion, distinct bare and physical spectra, gauge invariance, and the unresolved relativistic extension.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Anderson1963

open PhysicsLogic.Logic

namespace Fidelity

open PlasmaPoleFormulaReadout.Countermodels
open OriginalConductorResponseReadout
open OriginalSpectralRenormalizationReadout
open OriginalSpectrumComparisonReadout
open PlasmonFramework.Countermodels
open PhysicsLogic.Framework.BrokenSymmetryModeConversionContext.Countermodels

def uncoupledBridgeDependencySteps : List StepId :=
  [.realizeUncoupledBridge, .stateMatterSetup, .supplyGoldstoneCalculation]

def uncoupledGaplessDependencySteps : List StepId :=
  [.deriveUncoupledGaplessMode, .stateMatterSetup, .supplyGoldstoneCalculation]

def responseFormulaDependencySteps : List StepId :=
  [.retainPlasmaPoleFormula, .stateResponseSetup, .supplyResponseCalculation]

def finitePoleDependencySteps : List StepId :=
  [.deriveFinitePole, .stateResponseSetup, .supplyResponseCalculation]

def lowFrequencyExclusionDependencySteps : List StepId :=
  [.deriveLowFrequencyExclusion, .stateResponseSetup, .supplyResponseCalculation]

def threeModeResponseDependencySteps : List StepId :=
  [.deriveThreeModeResponse, .stateResponseSetup, .supplyResponseCalculation]

def gaugeSetupDependencySteps : List StepId :=
  [.stateGaugeSetup, .stateResponseSetup, .stateGaugeLocalSetup]

def gaugeInvarianceDependencySteps : List StepId :=
  [.retainGaugeInvariance, .stateGaugeSetup, .stateResponseSetup, .stateGaugeLocalSetup]

def chargeConservationDependencySteps : List StepId :=
  [.retainChargeConservation, .stateGaugeSetup, .stateResponseSetup, .stateGaugeLocalSetup]

def invariantMassiveResponseDependencySteps : List StepId :=
  [.deriveInvariantMassiveResponse, .retainPlasmaPoleFormula, .stateResponseSetup,
   .supplyResponseCalculation, .deriveFinitePole, .deriveLowFrequencyExclusion,
   .retainGaugeInvariance, .stateGaugeSetup, .stateGaugeLocalSetup, .retainChargeConservation]

def undressedZeroMassSupportDependencySteps : List StepId :=
  [.deriveUndressedZeroMassSupport, .stateUndressedResponseSetup,
   .supplyUndressedSpectrumCriterion]

def conversionSetupDependencySteps : List StepId :=
  [.stateConversionSetup, .deriveUncoupledGaplessMode, .stateMatterSetup,
   .supplyGoldstoneCalculation, .stateConversionLocalSetup]

def conversionBridgeDependencySteps : List StepId :=
  [.realizeConversionBridge, .stateConversionSetup, .deriveUncoupledGaplessMode,
   .stateMatterSetup, .supplyGoldstoneCalculation, .stateConversionLocalSetup,
   .supplyConversionCalculation]

def finitePlasmonDependencySteps : List StepId :=
  [.deriveFinitePlasmon, .stateConversionSetup, .deriveUncoupledGaplessMode,
   .stateMatterSetup, .supplyGoldstoneCalculation, .stateConversionLocalSetup,
   .realizeConversionBridge, .supplyConversionCalculation]

def originalModeAbsentDependencySteps : List StepId :=
  [.removeOriginalModeFromPhysicalSpectrum, .stateConversionSetup,
   .deriveUncoupledGaplessMode, .stateMatterSetup, .supplyGoldstoneCalculation,
   .stateConversionLocalSetup, .supplyConversionCalculation]

def noMasslessPhysicalSpectrumDependencySteps : List StepId :=
  [.deriveNoMasslessPhysicalSpectrum, .stateConversionSetup, .deriveUncoupledGaplessMode,
   .stateMatterSetup, .supplyGoldstoneCalculation, .stateConversionLocalSetup,
   .supplyConversionCalculation]

def undressedPhysicalContrastDependencySteps : List StepId :=
  [.retainUndressedPhysicalSpectrumContrast, .deriveUndressedZeroMassSupport,
   .stateUndressedResponseSetup, .supplyUndressedSpectrumCriterion,
   .deriveNoMasslessPhysicalSpectrum, .stateConversionSetup, .deriveUncoupledGaplessMode,
   .stateMatterSetup, .supplyGoldstoneCalculation, .stateConversionLocalSetup,
   .supplyConversionCalculation]

def gaugeDistinctionDependencySteps : List StepId :=
  [.distinguishRepresentationFromObservables, .stateRepresentationNoninvariance,
   .stateObservableGaugeInvariance]

def analogySetupDependencySteps : List StepId :=
  [.stateAnalogySetup, .deriveFinitePole, .stateResponseSetup, .supplyResponseCalculation,
   .deriveThreeModeResponse, .stateAnalogyLocalSetup]

def vectorAnalogyDependencySteps : List StepId :=
  [.inferMassiveVectorAnalogy, .stateAnalogySetup, .deriveFinitePole, .stateResponseSetup,
   .supplyResponseCalculation, .deriveThreeModeResponse, .stateAnalogyLocalSetup,
   .stateAnalogyInterpretation]

def analogyQualificationDependencySteps : List StepId :=
  [.retainNonrelativisticQualification, .stateAnalogySetup, .deriveFinitePole,
   .stateResponseSetup, .supplyResponseCalculation, .deriveThreeModeResponse,
   .stateAnalogyLocalSetup]

def nonAbelianScopeDependencySteps : List StepId :=
  [.retainNonAbelianScope, .stateProgramScope]

def baryonScopeDependencySteps : List StepId :=
  [.retainBaryonScope, .stateProgramScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .matterSetup, expectedSteps := [.stateMatterSetup] },
   { claim := .goldstoneCalculation, expectedSteps := [.supplyGoldstoneCalculation] },
   { claim := .uncoupledBridge, expectedSteps := uncoupledBridgeDependencySteps },
   { claim := .uncoupledGapless, expectedSteps := uncoupledGaplessDependencySteps },
   { claim := .responseSetup, expectedSteps := [.stateResponseSetup] },
   { claim := .responseCalculation, expectedSteps := [.supplyResponseCalculation] },
   { claim := .responseFormula, expectedSteps := responseFormulaDependencySteps },
   { claim := .finitePole, expectedSteps := finitePoleDependencySteps },
   { claim := .lowFrequencyExclusion, expectedSteps := lowFrequencyExclusionDependencySteps },
   { claim := .threeModeResponse, expectedSteps := threeModeResponseDependencySteps },
   { claim := .gaugeLocalSetup, expectedSteps := [.stateGaugeLocalSetup] },
   { claim := .gaugeSetup, expectedSteps := gaugeSetupDependencySteps },
   { claim := .gaugeInvariance, expectedSteps := gaugeInvarianceDependencySteps },
   { claim := .chargeConservation, expectedSteps := chargeConservationDependencySteps },
   { claim := .invariantMassiveResponse, expectedSteps := invariantMassiveResponseDependencySteps },
   { claim := .undressedResponseSetup, expectedSteps := [.stateUndressedResponseSetup] },
   { claim := .undressedCriterion, expectedSteps := [.supplyUndressedSpectrumCriterion] },
   { claim := .undressedZeroMassSupport, expectedSteps := undressedZeroMassSupportDependencySteps },
   { claim := .conversionLocalSetup, expectedSteps := [.stateConversionLocalSetup] },
   { claim := .conversionSetup, expectedSteps := conversionSetupDependencySteps },
   { claim := .conversionCalculation, expectedSteps := [.supplyConversionCalculation] },
   { claim := .conversionBridge, expectedSteps := conversionBridgeDependencySteps },
   { claim := .finitePlasmon, expectedSteps := finitePlasmonDependencySteps },
   { claim := .originalModeAbsent, expectedSteps := originalModeAbsentDependencySteps },
   { claim := .noMasslessPhysicalSpectrum, expectedSteps := noMasslessPhysicalSpectrumDependencySteps },
   { claim := .undressedPhysicalContrast, expectedSteps := undressedPhysicalContrastDependencySteps },
   { claim := .representationNoninvariance, expectedSteps := [.stateRepresentationNoninvariance] },
   { claim := .observableGaugeInvariance, expectedSteps := [.stateObservableGaugeInvariance] },
   { claim := .gaugeDistinction, expectedSteps := gaugeDistinctionDependencySteps },
   { claim := .analogyLocalSetup, expectedSteps := [.stateAnalogyLocalSetup] },
   { claim := .analogySetup, expectedSteps := analogySetupDependencySteps },
   { claim := .analogyInterpretation, expectedSteps := [.stateAnalogyInterpretation] },
   { claim := .vectorAnalogy, expectedSteps := vectorAnalogyDependencySteps },
   { claim := .analogyQualification, expectedSteps := analogyQualificationDependencySteps },
   { claim := .scope, expectedSteps := [.stateProgramScope] },
   { claim := .nonAbelianScope, expectedSteps := nonAbelianScopeDependencySteps },
   { claim := .baryonScope, expectedSteps := baryonScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .matterSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .goldstoneCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .uncoupledBridge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .uncoupledGapless,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .responseSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .responseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .responseFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .finitePole,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .lowFrequencyExclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .threeModeResponse,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .gaugeLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .gaugeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .gaugeInvariance,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .chargeConservation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .invariantMassiveResponse,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .undressedResponseSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .undressedCriterion,
     expectedStatuses := [.paperDerivation] },
   { claim := .undressedZeroMassSupport,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .conversionLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .conversionSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .conversionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .conversionBridge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .finitePlasmon,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .originalModeAbsent,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .noMasslessPhysicalSpectrum,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .undressedPhysicalContrast,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .representationNoninvariance,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .observableGaugeInvariance,
     expectedStatuses := [.paperDerivation] },
   { claim := .gaugeDistinction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .analogyLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .analogySetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .analogyInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .vectorAnalogy,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .analogyQualification,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .nonAbelianScope,
     expectedStatuses := [.openObligation] },
   { claim := .baryonScope,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .uncoupledMatterSetup, expectedRoutes := [] },
   { route := .uncoupledGoldstone, expectedRoutes := [.uncoupledMatterSetup] },
   { route := .plasmaResponse, expectedRoutes := [] },
   { route := .gaugeInvariantMass, expectedRoutes := [.plasmaResponse] },
   { route := .undressedSpectrumCriterion, expectedRoutes := [] },
   { route := .superconductingConversion, expectedRoutes := [.uncoupledGoldstone, .undressedSpectrumCriterion] },
   { route := .representationAndGauge, expectedRoutes := [] },
   { route := .relativisticAnalogy, expectedRoutes := [.plasmaResponse] },
   { route := .programScope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedPlasmaFrequencyNotPrintedPoleEquations
  | conversionSetupNotConversionCalculation
  | modeConversionNotFiniteFrequency
  | finiteConvertedModeNotOriginalModeRemoval
  | conversionRouteNotSpontaneousBreaking
  | goldstoneSpectrumNotActiveCoulombInteraction
  | goldstoneOriginAndInteractionNotConversion
  | conductorResponseNotSelfConsistentInducedField
  | inducedFieldNotCorrectDressedRatio
  | screenedFieldNotPlasmaPole
  | finiteGaugePoleNotGaplessNormalMatter
  | gaplessNormalMatterNotMasslessGaugeSector
  | gappedGaugeSectorNotFullyGappedNormalSpectrum
  | oneLongitudinalModeNotTwoTransverseModes
  | longWavelengthDegeneracyNotFiniteMomentumDegeneracy
  | finitePlasmaPoleNotSpectralSaturation
  | ordinaryPolarizabilityNotConductorSaturation
  | conductorSaturationNotPositiveRenormalization
  | ordinaryRenormalizationNotConductorRenormalization
  | spectralSaturationNotSurfaceChargeRelocation
  | surfaceChargeNotLocalizedCharge
  | localizedChargeLossNotParticleLoss
  | particleConservationNotLocalizedChargeRetention
  | zeroMomentumPoleNotAllMomentumSingularity
  | normalConductorNotSuperconductingSystem
  | normalGaplessMatterNotGaplessSuperconductor
  | superconductingMatterGapNotNormalMatterGap
  | uncoupledGoldstoneNotFinalPhysicalZeroMode
  | representationNoninvarianceNotObservableGaugeViolation
  | positiveGravitationalScaleNotStableMass
  | phononGravitonCountNotStableTensorMode
  | normalGaugeGapNotSuperconductingMatterGap
  | conductorResponseNotSuperconductingGoldstoneConversion
  | unfinishedNonAbelianProgramNotBaryonGaugeModel
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedPlasmaFrequencyNotPrintedPoleEquations =>
      PaperFidelity.Separates
        (NamedFiniteFrequencyOutputsAt zeroResponseCoefficient)
        (zeroResponseCoefficient.EquationsFourSevenAndEightAt)
  | .conversionSetupNotConversionCalculation =>
      PaperFidelity.Separates
        (setupWithoutConversion.ModeConversionSetupAt () () .gapless .uncoupled .interacting () ())
        (setupWithoutConversion.ModeConversionCalculationAt () () .gapless .finite .uncoupled .interacting () ())
  | .modeConversionNotFiniteFrequency =>
      PaperFidelity.Separates
        (conversionWithoutFiniteFrequency.modeConvertedInto .gapless .finite () ())
        (conversionWithoutFiniteFrequency.finiteFrequencyMode .finite)
  | .finiteConvertedModeNotOriginalModeRemoval =>
      PaperFidelity.Separates
        (finalSpectrumRetainsOriginalMode.finiteFrequencyMode .finite)
        (¬finalSpectrumRetainsOriginalMode.spectrumContext.modeInSpectrum .gapless .interacting)
  | .conversionRouteNotSpontaneousBreaking =>
      PaperFidelity.Separates
        (conversionWithoutBrokenSymmetry.ModeConversionRouteApplicableAt () () .gapless .finite .uncoupled .interacting () ())
        (conversionWithoutBrokenSymmetry.GoldstoneOriginatedConversionRouteApplicableAt () () .gapless .finite .uncoupled .interacting () ())
  | .goldstoneSpectrumNotActiveCoulombInteraction =>
      PaperFidelity.Separates
        (goldstoneWithoutInteraction.spectrumContext.GoldstoneSpectrumRouteApplicableAt (goldstoneWithoutInteraction.goldstoneSpectrumCalculationAt () () .uncoupled))
        (goldstoneWithoutInteraction.ModeConversionSetupAt () () .gapless .uncoupled .interacting () ())
  | .goldstoneOriginAndInteractionNotConversion =>
      PaperFidelity.Separates
        (originAndInteractionWithoutConversion.ModeConversionSetupAt () () .gapless .uncoupled .interacting () ())
        (originAndInteractionWithoutConversion.ModeConversionCalculationAt () () .gapless .finite .uncoupled .interacting () ())
  | .conductorResponseNotSelfConsistentInducedField =>
      PaperFidelity.Separates
        (conductorResponseWithoutSelfConsistentInducedField.responseCoefficientValue =
          4)
        (conductorResponseWithoutSelfConsistentInducedField.HasOriginalConductorResponseAndSelfConsistentScreening)
  | .inducedFieldNotCorrectDressedRatio =>
      PaperFidelity.Separates
        (inducedFieldWithoutCorrectDressedRatio.inducedFieldValue = -4)
        (inducedFieldWithoutCorrectDressedRatio.HasOriginalConductorResponseAndSelfConsistentScreening)
  | .screenedFieldNotPlasmaPole =>
      PaperFidelity.Separates
        (screenedConductorWithoutOriginalPlasmaPole.dressedFieldRatioValue =
          1 / 5)
        (screenedConductorWithoutOriginalPlasmaPole.HasOriginalGappedGaugeSectorAndGaplessNormalMatter)
  | .finiteGaugePoleNotGaplessNormalMatter =>
      PaperFidelity.Separates
        (0 < finiteGaugePoleWithoutGaplessNormalMatter.gaugeSectorGapSquaredOverPiValue)
        (finiteGaugePoleWithoutGaplessNormalMatter.HasOriginalGappedGaugeSectorAndGaplessNormalMatter)
  | .gaplessNormalMatterNotMasslessGaugeSector =>
      PaperFidelity.Separates
        (physicalOriginalNormalConductorReadout.normalMatterGapSquaredValue = 0)
        (physicalOriginalNormalConductorReadout.gaugeSectorGapSquaredOverPiValue =
          0)
  | .gappedGaugeSectorNotFullyGappedNormalSpectrum =>
      PaperFidelity.Separates
        (0 < physicalOriginalNormalConductorReadout.gaugeSectorGapSquaredOverPiValue)
        (0 < physicalOriginalNormalConductorReadout.normalMatterGapSquaredValue)
  | .oneLongitudinalModeNotTwoTransverseModes =>
      PaperFidelity.Separates
        (oneLongitudinalModeWithoutTwoTransverseModes.longitudinalModeCountValue =
          1)
        (oneLongitudinalModeWithoutTwoTransverseModes.HasOriginalThreeModesAndDistinctFiniteMomentumDispersions)
  | .longWavelengthDegeneracyNotFiniteMomentumDegeneracy =>
      PaperFidelity.Separates
        (physicalOriginalNormalConductorReadout.longitudinalLongWavelengthFrequencySquaredOverPiValue =
          physicalOriginalNormalConductorReadout.transverseLongWavelengthFrequencySquaredOverPiValue)
        (physicalOriginalNormalConductorReadout.longitudinalFiniteMomentumFrequencySquaredOverPiValue =
          physicalOriginalNormalConductorReadout.transverseFiniteMomentumFrequencySquaredOverPiValue)
  | .finitePlasmaPoleNotSpectralSaturation =>
      PaperFidelity.Separates
        (0 < physicalOriginalNormalConductorReadout.poleMassSquaredOverPiValue)
        (ordinaryPolarizabilityWithoutConductorSaturation.HasOriginalSaturatedConductorAndUnsaturatedPolarizableVacuum)
  | .ordinaryPolarizabilityNotConductorSaturation =>
      PaperFidelity.Separates
        (0 < ordinaryPolarizabilityWithoutConductorSaturation.ordinaryPolarizableSpectralWeightValue)
        (ordinaryPolarizabilityWithoutConductorSaturation.conductingSpectralWeightValue =
          1)
  | .conductorSaturationNotPositiveRenormalization =>
      PaperFidelity.Separates
        (physicalOriginalConductorSpectralSaturationReadout.conductingSpectralWeightValue =
          1)
        (0 < physicalOriginalConductorSpectralSaturationReadout.conductingRenormalizationValue)
  | .ordinaryRenormalizationNotConductorRenormalization =>
      PaperFidelity.Separates
        (0 < physicalOriginalConductorSpectralSaturationReadout.ordinaryRenormalizationValue)
        (0 < physicalOriginalConductorSpectralSaturationReadout.conductingRenormalizationValue)
  | .spectralSaturationNotSurfaceChargeRelocation =>
      PaperFidelity.Separates
        (conductorSaturationWithoutSurfaceChargeRelocation.conductingSpectralWeightValue =
          1)
        (conductorSaturationWithoutSurfaceChargeRelocation.HasOriginalSurfaceChargeAndSeparateParticleConservation)
  | .surfaceChargeNotLocalizedCharge =>
      PaperFidelity.Separates
        (0 < physicalOriginalConductorSpectralSaturationReadout.surfaceChargeValue)
        (0 < physicalOriginalConductorSpectralSaturationReadout.localizedDressedChargeValue)
  | .localizedChargeLossNotParticleLoss =>
      PaperFidelity.Separates
        (physicalOriginalConductorSpectralSaturationReadout.localizedDressedChargeValue =
          0)
        (physicalOriginalConductorSpectralSaturationReadout.particleNumberAfterValue ≠
          physicalOriginalConductorSpectralSaturationReadout.particleNumberBeforeValue)
  | .particleConservationNotLocalizedChargeRetention =>
      PaperFidelity.Separates
        (physicalOriginalConductorSpectralSaturationReadout.particleNumberAfterValue =
          physicalOriginalConductorSpectralSaturationReadout.particleNumberBeforeValue)
        (physicalOriginalConductorSpectralSaturationReadout.localizedDressedChargeValue =
          physicalOriginalConductorSpectralSaturationReadout.bareChargeValue)
  | .zeroMomentumPoleNotAllMomentumSingularity =>
      PaperFidelity.Separates
        (0 < physicalOriginalConductorSpectralSaturationReadout.zeroMomentumPolarizabilityPoleResidueValue)
        (0 < physicalOriginalConductorSpectralSaturationReadout.nonzeroMomentumPolarizabilityPoleResidueValue)
  | .normalConductorNotSuperconductingSystem =>
      PaperFidelity.Separates
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.normalConductorIdentifierValue =
          1)
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.normalConductorIdentifierValue =
          physicalOriginalNormalSuperconductingAndGravitationalReadout.superconductorIdentifierValue)
  | .normalGaplessMatterNotGaplessSuperconductor =>
      PaperFidelity.Separates
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.normalMatterGapSquaredValue =
          0)
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.superconductingMatterGapSquaredValue =
          0)
  | .superconductingMatterGapNotNormalMatterGap =>
      PaperFidelity.Separates
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.superconductingMatterGapSquaredValue)
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.normalMatterGapSquaredValue)
  | .uncoupledGoldstoneNotFinalPhysicalZeroMode =>
      PaperFidelity.Separates
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.uncoupledGoldstoneGapSquaredValue =
          0)
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.convertedGoldstoneGapSquaredOverPiValue =
          0)
  | .representationNoninvarianceNotObservableGaugeViolation =>
      PaperFidelity.Separates
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.representationNoninvarianceCountValue)
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.observableGaugeViolationCountValue)
  | .positiveGravitationalScaleNotStableMass =>
      PaperFidelity.Separates
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.gravitationalPlasmaFrequencySquaredOverPiValue)
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.gravitationalSignedModeFrequencySquaredOverPiValue)
  | .phononGravitonCountNotStableTensorMode =>
      PaperFidelity.Separates
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.massiveTensorPolarizationCountValue =
          5)
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.gravitationalSignedModeFrequencySquaredOverPiValue)
  | .normalGaugeGapNotSuperconductingMatterGap =>
      PaperFidelity.Separates
        (0 < normalGaugeGapWithoutSuperconductingMatterGap.normalGaugeGapSquaredOverPiValue)
        (normalGaugeGapWithoutSuperconductingMatterGap.HasOriginalGaplessNormalMatterAndGappedSuperconductor)
  | .conductorResponseNotSuperconductingGoldstoneConversion =>
      PaperFidelity.Separates
        (physicalOriginalNormalConductorReadout.responseCoefficientValue = 4)
        (conductorResponseWithoutSuperconductingGoldstone.HasOriginalGoldstoneConversionWithoutPhysicalGaugeViolation)
  | .unfinishedNonAbelianProgramNotBaryonGaugeModel =>
      PaperFidelity.Separates
        (physicalOriginalNormalSuperconductingAndGravitationalReadout.establishedNonAbelianModelCountValue =
          0)
        (0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.establishedBaryonGaugeConservationModelCountValue)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedPlasmaFrequencyNotPrintedPoleEquations =>
      exact named_finite_frequency_outputs_do_not_supply_equations_four_seven_and_eight
  | conversionSetupNotConversionCalculation =>
      exact setup_does_not_perform_conversion_calculation
  | modeConversionNotFiniteFrequency =>
      exact conversion_relation_does_not_imply_finite_frequency
  | finiteConvertedModeNotOriginalModeRemoval =>
      have witness := finite_converted_mode_does_not_remove_original_mode
      exact ⟨witness.2.1, fun absent => absent witness.2.2.2⟩
  | conversionRouteNotSpontaneousBreaking =>
      exact mode_conversion_does_not_reconstruct_spontaneous_breaking
  | goldstoneSpectrumNotActiveCoulombInteraction =>
      exact goldstone_spectrum_does_not_supply_active_interaction
  | goldstoneOriginAndInteractionNotConversion =>
      have witness := goldstone_origin_and_interaction_do_not_perform_conversion
      exact ⟨witness.2.1, witness.2.2⟩
  | conductorResponseNotSelfConsistentInducedField =>
      exact conductor_response_does_not_supply_self_consistent_induced_field
  | inducedFieldNotCorrectDressedRatio =>
      exact an_induced_field_does_not_fix_the_self_consistent_dressed_field_ratio
  | screenedFieldNotPlasmaPole =>
      exact a_self_consistently_screened_field_does_not_fix_the_plasma_pole
  | finiteGaugePoleNotGaplessNormalMatter =>
      exact a_finite_gauge_plasma_pole_does_not_make_normal_matter_gapless
  | gaplessNormalMatterNotMasslessGaugeSector =>
      exact gapless_normal_matter_does_not_make_the_gauge_sector_massless
  | gappedGaugeSectorNotFullyGappedNormalSpectrum =>
      exact a_gapped_gauge_sector_does_not_fully_gap_the_normal_plasma
  | oneLongitudinalModeNotTwoTransverseModes =>
      exact one_longitudinal_plasmon_does_not_supply_two_transverse_modes
  | longWavelengthDegeneracyNotFiniteMomentumDegeneracy =>
      exact
        equal_long_wavelength_plasma_frequencies_do_not_imply_equal_finite_momentum_dispersion
  | finitePlasmaPoleNotSpectralSaturation =>
      exact a_finite_plasma_pole_does_not_supply_saturated_spectral_weight
  | ordinaryPolarizabilityNotConductorSaturation =>
      exact ordinary_polarizability_does_not_saturate_the_conductor_sum_rule
  | conductorSaturationNotPositiveRenormalization =>
      exact
        saturated_conductor_spectral_weight_does_not_leave_positive_renormalization
  | ordinaryRenormalizationNotConductorRenormalization =>
      exact ordinary_positive_renormalization_does_not_extend_to_the_conductor
  | spectralSaturationNotSurfaceChargeRelocation =>
      exact spectral_saturation_does_not_supply_surface_charge_relocation
  | surfaceChargeNotLocalizedCharge =>
      exact surface_charge_is_not_a_localized_dressed_charge
  | localizedChargeLossNotParticleLoss =>
      exact loss_of_localized_charge_does_not_destroy_particle_conservation
  | particleConservationNotLocalizedChargeRetention =>
      exact conserved_particles_do_not_keep_the_bare_charge_localized
  | zeroMomentumPoleNotAllMomentumSingularity =>
      exact
        the_zero_momentum_polarizability_pole_is_not_a_pole_at_every_momentum
  | normalConductorNotSuperconductingSystem =>
      exact the_normal_plasma_is_not_the_superconducting_matter_system
  | normalGaplessMatterNotGaplessSuperconductor =>
      exact gapless_normal_matter_does_not_imply_gapless_superconducting_matter
  | superconductingMatterGapNotNormalMatterGap =>
      exact the_superconducting_matter_gap_does_not_gap_the_normal_plasma
  | uncoupledGoldstoneNotFinalPhysicalZeroMode =>
      exact the_uncoupled_goldstone_zero_mode_is_not_a_final_zero_mass_mode
  | representationNoninvarianceNotObservableGaugeViolation =>
      exact
        noninvariant_matter_representation_does_not_break_observable_gauge_symmetry
  | positiveGravitationalScaleNotStableMass =>
      exact
        a_positive_gravitational_frequency_scale_does_not_make_the_mode_stable
  | phononGravitonCountNotStableTensorMode =>
      exact
        five_phonon_graviton_components_do_not_supply_a_stable_massive_tensor
  | normalGaugeGapNotSuperconductingMatterGap =>
      exact
        a_normal_plasma_gauge_gap_does_not_supply_the_superconducting_matter_gap
  | conductorResponseNotSuperconductingGoldstoneConversion =>
      exact conductor_response_does_not_supply_superconducting_goldstone_conversion
  | unfinishedNonAbelianProgramNotBaryonGaugeModel =>
      exact
        an_unfinished_nonabelian_program_does_not_construct_baryon_gauge_conservation

theorem fidelity_certificate
    {T : AndersonTypes}
    (context : SemanticContext T)
    (uncoupledMatterSetup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uncoupledMatterSetup)
    (uncoupledGoldstone : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uncoupledGoldstone)
    (plasmaResponse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .plasmaResponse)
    (gaugeInvariantMass : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaugeInvariantMass)
    (undressedSpectrumCriterion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .undressedSpectrumCriterion)
    (superconductingConversion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .superconductingConversion)
    (representationAndGauge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .representationAndGauge)
    (relativisticAnalogy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticAnalogy)
    (programScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .programScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | uncoupledMatterSetup => exact uncoupledMatterSetup
  | uncoupledGoldstone => exact uncoupledGoldstone
  | plasmaResponse => exact plasmaResponse
  | gaugeInvariantMass => exact gaugeInvariantMass
  | undressedSpectrumCriterion => exact undressedSpectrumCriterion
  | superconductingConversion => exact superconductingConversion
  | representationAndGauge => exact representationAndGauge
  | relativisticAnalogy => exact relativisticAnalogy
  | programScope => exact programScope

end Fidelity

end PhysicsLogic.Papers.Anderson1963
