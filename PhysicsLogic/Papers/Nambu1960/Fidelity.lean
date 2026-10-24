import PhysicsLogic.Papers.Nambu1960.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Nambu1960

All original source claims preserve the displayed Nambu matrix and quasiparticle-gap formulas, gauge-phase family, matrix Ward identity, longitudinal cancellation, zero- and finite-momentum collective modes, Coulomb plasma conversion, and retained approximation boundaries.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nambu1960

open PhysicsLogic.Logic
open PhysicsLogic.Framework

namespace Fidelity

open SuperconductivityFramework.Countermodels
open SelfConsistentSpectralGapContext.Countermodels
open TransverseMeissnerScreeningContext.Countermodels

def nonperturbativeSolutionDependencySteps : List StepId :=
  [.deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation]

def finiteGapDependencySteps : List StepId :=
  [.deriveFiniteGap, .stateGapSetup, .supplyGapCalculation, .supplyGapInterpretation]

def twoComponentFormulasDependencySteps : List StepId :=
  [.retainTwoComponentFormulas, .stateGapSetup]

def gapFormulaDependencySteps : List StepId :=
  [.retainGapFormula, .stateGapSetup, .supplyGapCalculation]

def brokenPhaseDependencySteps : List StepId :=
  [.realizeBrokenPhase, .stateGaugePhaseSetup]

def responseInvariantDependencySteps : List StepId :=
  [.retainCorrectedResponseInvariance, .deriveGaugeInvariantMeissner, .assembleMeissnerSetup,
   .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup, .supplyMeissnerCalculation,
   .deriveVanishingGaugeResponse, .deriveLongitudinalCancellation, .retainTransverseResponse,
   .stateMeissnerBridge]

def representativeAgreementDependencySteps : List StepId :=
  [.deriveRepresentativeAgreement, .stateSelectedRepresentatives,
   .retainCorrectedResponseInvariance, .deriveGaugeInvariantMeissner, .assembleMeissnerSetup,
   .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup, .supplyMeissnerCalculation,
   .deriveVanishingGaugeResponse, .deriveLongitudinalCancellation, .retainTransverseResponse,
   .stateMeissnerBridge]

def phaseFormulaDependencySteps : List StepId :=
  [.retainGaugePhaseFormula, .stateGaugePhaseSetup]

def wardSetupDependencySteps : List StepId :=
  [.assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup]

def wardIdentityDependencySteps : List StepId :=
  [.deriveWardIdentity, .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup,
   .supplyGapCalculation, .stateWardLocalSetup, .supplyWardCalculation]

def conservingCurrentDependencySteps : List StepId :=
  [.deriveConservingCurrent, .assembleWardSetup, .deriveNonperturbativeSolution,
   .stateGapSetup, .supplyGapCalculation, .stateWardLocalSetup, .supplyWardCalculation]

def wardFormulaDependencySteps : List StepId :=
  [.retainWardFormula, .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup,
   .supplyGapCalculation, .stateWardLocalSetup, .supplyWardCalculation]

def meissnerSetupDependencySteps : List StepId :=
  [.assembleMeissnerSetup, .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup,
   .supplyGapCalculation, .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup]

def longitudinalCancellationDependencySteps : List StepId :=
  [.deriveLongitudinalCancellation, .assembleMeissnerSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup, .supplyMeissnerCalculation]

def vanishingGaugeResponseDependencySteps : List StepId :=
  [.deriveVanishingGaugeResponse, .assembleMeissnerSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup, .deriveLongitudinalCancellation,
   .supplyMeissnerCalculation]

def retainedTransverseResponseDependencySteps : List StepId :=
  [.retainTransverseResponse, .assembleMeissnerSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup, .supplyMeissnerCalculation]

def invariantMeissnerDependencySteps : List StepId :=
  [.deriveGaugeInvariantMeissner, .assembleMeissnerSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup, .supplyMeissnerCalculation,
   .deriveVanishingGaugeResponse, .deriveLongitudinalCancellation, .retainTransverseResponse,
   .stateMeissnerBridge]

def cancellationFormulaDependencySteps : List StepId :=
  [.retainCancellationFormula, .assembleMeissnerSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .deriveWardIdentity, .supplyWardCalculation,
   .deriveConservingCurrent, .stateMeissnerLocalSetup, .supplyMeissnerCalculation]

def zeroModeSetupDependencySteps : List StepId :=
  [.assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup]

def ladderBridgeDependencySteps : List StepId :=
  [.realizeLadderSpectrumBridge, .assembleZeroModeSetup, .stateGaugePhaseSetup,
   .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation]

def zeroModeSpectrumDependencySteps : List StepId :=
  [.deriveZeroModeSpectrum, .assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation]

def dispersionSetupDependencySteps : List StepId :=
  [.assembleDispersionSetup, .deriveZeroModeSpectrum, .assembleZeroModeSetup,
   .stateGaugePhaseSetup, .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup,
   .supplyGapCalculation, .stateWardLocalSetup, .stateZeroModeLocalSetup,
   .supplyZeroModeCalculation, .stateDispersionLocalSetup]

def collectiveBranchDependencySteps : List StepId :=
  [.deriveCollectiveBranch, .assembleDispersionSetup, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation,
   .stateDispersionLocalSetup, .supplyDispersionCalculation]

def dispersionFormulaDependencySteps : List StepId :=
  [.retainDispersionFormula, .assembleDispersionSetup, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation,
   .stateDispersionLocalSetup, .supplyDispersionCalculation]

def cloudSetupDependencySteps : List StepId :=
  [.assembleChargeCloudSetup, .deriveConservingCurrent, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .supplyWardCalculation, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .stateZeroModeLocalSetup,
   .supplyZeroModeCalculation, .stateChargeCloudLocalSetup]

def chargeCloudDependencySteps : List StepId :=
  [.deriveNonlocalChargeExchange, .assembleChargeCloudSetup, .deriveConservingCurrent,
   .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .supplyWardCalculation, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .stateZeroModeLocalSetup,
   .supplyZeroModeCalculation, .stateChargeCloudLocalSetup, .supplyChargeCloudCalculation]

def plasmaSetupDependencySteps : List StepId :=
  [.assemblePlasmaSetup, .deriveZeroModeSpectrum, .assembleZeroModeSetup,
   .stateGaugePhaseSetup, .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup,
   .supplyGapCalculation, .stateWardLocalSetup, .stateZeroModeLocalSetup,
   .supplyZeroModeCalculation, .statePlasmaLocalSetup]

def plasmaBridgeDependencySteps : List StepId :=
  [.realizePlasmaBridge, .assemblePlasmaSetup, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation,
   .statePlasmaLocalSetup, .supplyPlasmaCalculation]

def plasmaShiftDependencySteps : List StepId :=
  [.derivePlasmaShift, .assemblePlasmaSetup, .deriveZeroModeSpectrum, .assembleZeroModeSetup,
   .stateGaugePhaseSetup, .assembleWardSetup, .deriveNonperturbativeSolution, .stateGapSetup,
   .supplyGapCalculation, .stateWardLocalSetup, .stateZeroModeLocalSetup,
   .supplyZeroModeCalculation, .statePlasmaLocalSetup, .supplyPlasmaCalculation,
   .realizePlasmaBridge]

def zeroPoleRemovalDependencySteps : List StepId :=
  [.removeZeroFrequencyPole, .assemblePlasmaSetup, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation,
   .statePlasmaLocalSetup, .supplyPlasmaCalculation]

def chargeLimitDependencySteps : List StepId :=
  [.deriveChargeEigenstateLimit, .assemblePlasmaSetup, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation,
   .statePlasmaLocalSetup, .supplyPlasmaCalculation]

def plasmaFormulaDependencySteps : List StepId :=
  [.retainPlasmaFormula, .assemblePlasmaSetup, .deriveZeroModeSpectrum,
   .assembleZeroModeSetup, .stateGaugePhaseSetup, .assembleWardSetup,
   .deriveNonperturbativeSolution, .stateGapSetup, .supplyGapCalculation,
   .stateWardLocalSetup, .stateZeroModeLocalSetup, .supplyZeroModeCalculation,
   .statePlasmaLocalSetup, .supplyPlasmaCalculation]

def higherFieldScopeDependencySteps : List StepId :=
  [.retainHigherFieldScope, .stateApproximationScope]

def neglectedTermScopeDependencySteps : List StepId :=
  [.retainNeglectedTermScope, .stateApproximationScope]

def hartreeFockScopeDependencySteps : List StepId :=
  [.retainBeyondHartreeFockScope, .stateApproximationScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .gapSetup, expectedSteps := [.stateGapSetup] },
   { claim := .gapCalculation, expectedSteps := [.supplyGapCalculation] },
   { claim := .gapBridge, expectedSteps := [.supplyGapInterpretation] },
   { claim := .nonperturbativeSolution, expectedSteps := nonperturbativeSolutionDependencySteps },
   { claim := .finiteGap, expectedSteps := finiteGapDependencySteps },
   { claim := .twoComponentFormulas, expectedSteps := twoComponentFormulasDependencySteps },
   { claim := .gapFormula, expectedSteps := gapFormulaDependencySteps },
   { claim := .phaseSetup, expectedSteps := [.stateGaugePhaseSetup] },
   { claim := .brokenPhase, expectedSteps := brokenPhaseDependencySteps },
   { claim := .representatives, expectedSteps := [.stateSelectedRepresentatives] },
   { claim := .responseInvariant, expectedSteps := responseInvariantDependencySteps },
   { claim := .representativeAgreement, expectedSteps := representativeAgreementDependencySteps },
   { claim := .phaseFormula, expectedSteps := phaseFormulaDependencySteps },
   { claim := .wardLocalSetup, expectedSteps := [.stateWardLocalSetup] },
   { claim := .wardSetup, expectedSteps := wardSetupDependencySteps },
   { claim := .wardCalculation, expectedSteps := [.supplyWardCalculation] },
   { claim := .wardIdentity, expectedSteps := wardIdentityDependencySteps },
   { claim := .conservingCurrent, expectedSteps := conservingCurrentDependencySteps },
   { claim := .wardFormula, expectedSteps := wardFormulaDependencySteps },
   { claim := .meissnerLocalSetup, expectedSteps := [.stateMeissnerLocalSetup] },
   { claim := .meissnerSetup, expectedSteps := meissnerSetupDependencySteps },
   { claim := .meissnerCalculation, expectedSteps := [.supplyMeissnerCalculation] },
   { claim := .longitudinalCancellation, expectedSteps := longitudinalCancellationDependencySteps },
   { claim := .vanishingGaugeResponse, expectedSteps := vanishingGaugeResponseDependencySteps },
   { claim := .retainedTransverseResponse, expectedSteps := retainedTransverseResponseDependencySteps },
   { claim := .meissnerBridge, expectedSteps := [.stateMeissnerBridge] },
   { claim := .invariantMeissner, expectedSteps := invariantMeissnerDependencySteps },
   { claim := .cancellationFormula, expectedSteps := cancellationFormulaDependencySteps },
   { claim := .zeroModeLocalSetup, expectedSteps := [.stateZeroModeLocalSetup] },
   { claim := .zeroModeSetup, expectedSteps := zeroModeSetupDependencySteps },
   { claim := .zeroModeCalculation, expectedSteps := [.supplyZeroModeCalculation] },
   { claim := .ladderBridge, expectedSteps := ladderBridgeDependencySteps },
   { claim := .zeroModeSpectrum, expectedSteps := zeroModeSpectrumDependencySteps },
   { claim := .dispersionLocalSetup, expectedSteps := [.stateDispersionLocalSetup] },
   { claim := .dispersionSetup, expectedSteps := dispersionSetupDependencySteps },
   { claim := .dispersionCalculation, expectedSteps := [.supplyDispersionCalculation] },
   { claim := .collectiveBranch, expectedSteps := collectiveBranchDependencySteps },
   { claim := .dispersionFormula, expectedSteps := dispersionFormulaDependencySteps },
   { claim := .cloudLocalSetup, expectedSteps := [.stateChargeCloudLocalSetup] },
   { claim := .cloudSetup, expectedSteps := cloudSetupDependencySteps },
   { claim := .cloudCalculation, expectedSteps := [.supplyChargeCloudCalculation] },
   { claim := .chargeCloud, expectedSteps := chargeCloudDependencySteps },
   { claim := .plasmaLocalSetup, expectedSteps := [.statePlasmaLocalSetup] },
   { claim := .plasmaSetup, expectedSteps := plasmaSetupDependencySteps },
   { claim := .plasmaCalculation, expectedSteps := [.supplyPlasmaCalculation] },
   { claim := .plasmaBridge, expectedSteps := plasmaBridgeDependencySteps },
   { claim := .plasmaShift, expectedSteps := plasmaShiftDependencySteps },
   { claim := .zeroPoleRemoval, expectedSteps := zeroPoleRemovalDependencySteps },
   { claim := .chargeLimit, expectedSteps := chargeLimitDependencySteps },
   { claim := .plasmaFormula, expectedSteps := plasmaFormulaDependencySteps },
   { claim := .scope, expectedSteps := [.stateApproximationScope] },
   { claim := .higherFieldScope, expectedSteps := higherFieldScopeDependencySteps },
   { claim := .neglectedTermScope, expectedSteps := neglectedTermScopeDependencySteps },
   { claim := .hartreeFockScope, expectedSteps := hartreeFockScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .gapSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .gapCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .gapBridge,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .nonperturbativeSolution,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .finiteGap,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .twoComponentFormulas,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .gapFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .phaseSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .brokenPhase,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .representatives,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .responseInvariant,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .representativeAgreement,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .phaseFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .wardLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .wardSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .wardCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .wardIdentity,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .conservingCurrent,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .wardFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .meissnerLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .meissnerSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .meissnerCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .longitudinalCancellation,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .vanishingGaugeResponse,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .retainedTransverseResponse,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .meissnerBridge,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .invariantMeissner,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .cancellationFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .zeroModeLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .zeroModeSetup,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation] },
   { claim := .zeroModeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .ladderBridge,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .zeroModeSpectrum,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .dispersionLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dispersionSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .dispersionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .collectiveBranch,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .dispersionFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .cloudLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .cloudSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .controlledApproximation] },
   { claim := .cloudCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .chargeCloud,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .plasmaLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .plasmaSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .controlledApproximation] },
   { claim := .plasmaCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .plasmaBridge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .plasmaShift,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .zeroPoleRemoval,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .chargeLimit,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .plasmaFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .higherFieldScope,
     expectedStatuses := [.openObligation] },
   { claim := .neglectedTermScope,
     expectedStatuses := [.openObligation] },
   { claim := .hartreeFockScope,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .selfConsistentGap, expectedRoutes := [] },
   { route := .gaugePhaseFamily, expectedRoutes := [] },
   { route := .wardIdentity, expectedRoutes := [.selfConsistentGap] },
   { route := .gaugeInvariantMeissner, expectedRoutes := [.gaugePhaseFamily, .wardIdentity] },
   { route := .zeroMomentumCollective, expectedRoutes := [.gaugePhaseFamily, .wardIdentity] },
   { route := .finiteMomentumDispersion, expectedRoutes := [.zeroMomentumCollective] },
   { route := .quasiparticleChargeCloud, expectedRoutes := [.wardIdentity, .zeroMomentumCollective] },
   { route := .coulombPlasmaShift, expectedRoutes := [.zeroMomentumCollective] },
   { route := .approximationBoundary, expectedRoutes := [] }]

inductive BoundaryId where
  | namedQuasiparticleGapNotEquationTwoFifteen
  | namedWardCancellationNotPrintedMatrixFormulas
  | namedCollectivePlasmaModesNotPrintedDispersion
  | selfConsistencySetupNotGapSolution
  | nontrivialSolutionNotSpectralGapInterpretation
  | finiteGapNotSelfConsistentOrigin
  | establishedGapNotTransverseResponseSetup
  | calculatedCurrentNotScreeningSign
  | opposingCurrentNotBulkFieldExclusion
  | scalarProjectionNotTensorWardCancellation
  | displayedCancellationNotUncheckedCNumber
  | displayedCancellationNotUncheckedPolarization
  | zeroWavevectorCancellationNotFiniteGaugeMode
  | gaugeInvarianceNotLondonLimit
  | qualifiedTransverseCorrectionNotExactEquality
  | asymptoticOrderNotSelectedFiniteErrorBar
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedQuasiparticleGapNotEquationTwoFifteen =>
      PaperFidelity.Separates
        (hasNamedQuasiparticleGap wrongNamedQuasiparticleGap)
        (retainsEquationTwoFifteen wrongNamedQuasiparticleGap)
  | .namedWardCancellationNotPrintedMatrixFormulas =>
      PaperFidelity.Separates
        (hasNamedWardAndCancellationOutputs wrongNamedWardAndCancellationOutputs)
        (retainsEquationsFourFourAndFiveNine wrongNamedWardAndCancellationOutputs)
  | .namedCollectivePlasmaModesNotPrintedDispersion =>
      PaperFidelity.Separates
        (hasNamedCollectiveAndPlasmaOutputs wrongNamedCollectiveAndPlasmaOutputs)
        (retainsEquationsSixElevenAndEightEleven wrongNamedCollectiveAndPlasmaOutputs)
  | .selfConsistencySetupNotGapSolution =>
      PaperFidelity.Separates
        (setupWithoutSolution.GapEquationSetupAt setupWithoutSolutionModel)
        (setupWithoutSolution.GapSolutionCalculationAt setupWithoutSolutionModel)
  | .nontrivialSolutionNotSpectralGapInterpretation =>
      PaperFidelity.Separates
        (solutionWithoutSpectralInterpretationModel.nontrivialSolutionAt () () ())
        (solutionWithoutSpectralInterpretation.SpectralGapBridgeAt
          solutionWithoutSpectralInterpretationModel)
  | .finiteGapNotSelfConsistentOrigin =>
      PaperFidelity.Separates
        (finiteGapWithoutSelfConsistencyModel.finiteGap () ∧
          finiteGapWithoutSelfConsistencyModel.spectrumGappedBy () ())
        (finiteGapWithoutSelfConsistency.GapEquationSetupAt
          finiteGapWithoutSelfConsistencyModel)
  | .establishedGapNotTransverseResponseSetup =>
      PaperFidelity.Separates
        (completeGapRoute.EstablishedSelfConsistentSpectralGapAt completeGapModel)
        (gapEstablishedButResponseRejected.TransverseResponseSetupAt gapRejectedModel)
  | .calculatedCurrentNotScreeningSign =>
      PaperFidelity.Separates
        (calculatedCurrentWithoutScreeningModel.inducedCurrentCalculatedAt
          () () () ())
        (calculatedCurrentWithoutScreeningModel.longWavelengthCurrentOpposesFieldAt
          () () ())
  | .opposingCurrentNotBulkFieldExclusion =>
      PaperFidelity.Separates
        (opposingCurrentWithoutFieldExclusionModel
          |>.longWavelengthCurrentOpposesFieldAt () () ())
        (opposingCurrentWithoutFieldExclusionModel
          |>.bulkFieldExcludedAt () () ())
  | .scalarProjectionNotTensorWardCancellation =>
      PaperFidelity.Separates
        (ActualResponseControls.scalarCancelledKernel.IsHermitian ∧
          dotProduct (SpatialCurrentResponse.complexWavevector ActualResponseControls.direction)
            (ActualResponseControls.scalarCancelledKernel.mulVec
              (SpatialCurrentResponse.complexWavevector ActualResponseControls.direction)) = 0)
        (SpatialCurrentResponse.GaugeInvariantAt ActualResponseControls.scalarCancelledKernel
          ActualResponseControls.direction)
  | .displayedCancellationNotUncheckedCNumber =>
      PaperFidelity.Separates
        (ActualResponseControls.uncancelledCNumber.EquationFiveNineAt ∧
          ActualResponseControls.uncancelledCNumber.total =
            ActualResponseControls.uncancelledCNumber.contact +
              ActualResponseControls.uncancelledCNumber.vertex +
                ActualResponseControls.uncancelledCNumber.cNumber +
                  ActualResponseControls.uncancelledCNumber.polarization)
        (SpatialCurrentResponse.GaugeInvariantAt ActualResponseControls.uncancelledCNumber.total
          ActualResponseControls.direction)
  | .displayedCancellationNotUncheckedPolarization =>
      PaperFidelity.Separates
        (ActualResponseControls.uncancelledPolarization.EquationFiveNineAt ∧
          SpatialCurrentResponse.WardContractionAt
            ActualResponseControls.uncancelledPolarization.cNumber ActualResponseControls.direction ∧
          ActualResponseControls.uncancelledPolarization.total =
            ActualResponseControls.uncancelledPolarization.contact +
              ActualResponseControls.uncancelledPolarization.vertex +
                ActualResponseControls.uncancelledPolarization.cNumber +
                  ActualResponseControls.uncancelledPolarization.polarization)
        (SpatialCurrentResponse.GaugeInvariantAt
          ActualResponseControls.uncancelledPolarization.total ActualResponseControls.direction)
  | .zeroWavevectorCancellationNotFiniteGaugeMode =>
      PaperFidelity.Separates
        (SpatialCurrentResponse.WardContractionAt (SpatialCurrentResponse.scalarKernel (-1)) 0 ∧
          ActualResponseControls.direction ≠ 0)
        (SpatialCurrentResponse.GaugeInvariantAt (SpatialCurrentResponse.scalarKernel (-1))
          ActualResponseControls.direction)
  | .gaugeInvarianceNotLondonLimit =>
      PaperFidelity.Separates
        (SpatialCurrentResponse.GaugeInvariantAt
          (ActualResponseControls.zeroResponseFamily.kernelAt 1) ActualResponseControls.direction ∧
          ActualResponseControls.direction ≠ 0 ∧ ActualResponseControls.probe ≠ 0)
        (∃ stiffness : Real, ActualResponseControls.zeroResponseFamily
          |>.NonvacuousTransverseLondonLimitAt stiffness)
  | .qualifiedTransverseCorrectionNotExactEquality =>
      PaperFidelity.Separates
        (ActualResponseControls.correctionFamily.RelativeOrderAtWeakCoupling ∧
          SpatialCurrentResponse.GaugeInvariantAt
            (ActualResponseControls.responseControl (1 / 10)).total ActualResponseControls.direction ∧
          (ActualResponseControls.responseFamily (1 / 10)).NonvacuousTransverseLondonLimitAt
            (ActualResponseControls.stiffness (1 / 10)))
        ((ActualResponseControls.responseControl (1 / 10)).total =
          (ActualResponseControls.responseControl 0).total)
  | .asymptoticOrderNotSelectedFiniteErrorBar =>
      PaperFidelity.Separates
        (ActualResponseControls.steepCorrectionFamily.RelativeOrderAtWeakCoupling ∧
          (ActualResponseControls.steepResponseFamily (1 / 1000)).NonvacuousTransverseLondonLimitAt
            (ActualResponseControls.steepCorrectionFamily.correctedAt (1 / 1000)))
        (abs (ActualResponseControls.steepCorrectionFamily.correctedAt (1 / 1000) -
          ActualResponseControls.steepCorrectionFamily.referenceAt (1 / 1000)) ≤
            abs (ActualResponseControls.steepCorrectionFamily.referenceAt (1 / 1000)))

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
  | namedQuasiparticleGapNotEquationTwoFifteen =>
      exact named_quasiparticle_gap_does_not_supply_equation_two_fifteen
  | namedWardCancellationNotPrintedMatrixFormulas =>
      exact named_ward_and_cancellation_outputs_do_not_supply_equations_four_four_and_five_nine
  | namedCollectivePlasmaModesNotPrintedDispersion =>
      exact named_collective_and_plasma_outputs_do_not_supply_equations_six_eleven_and_eight_eleven
  | selfConsistencySetupNotGapSolution =>
      exact self_consistency_setup_does_not_supply_nontrivial_solution
  | nontrivialSolutionNotSpectralGapInterpretation =>
      exact nontrivial_solution_does_not_identify_a_gapped_spectrum
  | finiteGapNotSelfConsistentOrigin =>
      have witness := finite_gap_label_does_not_establish_self_consistent_origin
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | establishedGapNotTransverseResponseSetup =>
      have witness :=
        established_gap_without_admissibility_does_not_supply_transverse_response_setup
      exact ⟨witness.1, witness.2.2⟩
  | calculatedCurrentNotScreeningSign =>
      exact calculated_induced_current_does_not_imply_screening_sign
  | opposingCurrentNotBulkFieldExclusion =>
      have witness := opposing_current_does_not_identify_bulk_field_exclusion
      exact ⟨witness.1, witness.2.1⟩
  | scalarProjectionNotTensorWardCancellation =>
      obtain ⟨hermitian, projection, notInvariant⟩ :=
        ActualResponseControls.scalar_longitudinal_projection_does_not_establish_tensor_cancellation
      exact ⟨⟨hermitian, projection⟩, notInvariant⟩
  | displayedCancellationNotUncheckedCNumber =>
      obtain ⟨contraction, assembled, notInvariant⟩ :=
        ActualResponseControls.equation_five_nine_does_not_control_an_unchecked_cnumber_term
      exact ⟨⟨contraction, assembled⟩, notInvariant⟩
  | displayedCancellationNotUncheckedPolarization =>
      obtain ⟨contraction, residual, assembled, notInvariant⟩ :=
        ActualResponseControls.equation_five_nine_does_not_control_an_unchecked_polarization_term
      exact ⟨⟨contraction, residual, assembled⟩, notInvariant⟩
  | zeroWavevectorCancellationNotFiniteGaugeMode =>
      obtain ⟨contraction, notInvariant⟩ :=
        ActualResponseControls.cancellation_at_zero_wavevector_does_not_test_a_finite_gauge_mode
      exact ⟨⟨contraction, ActualResponseControls.direction_is_nonzero⟩, notInvariant⟩
  | gaugeInvarianceNotLondonLimit =>
      obtain ⟨invariant, notLondon⟩ :=
        ActualResponseControls.gauge_invariance_does_not_supply_a_meissner_london_limit
      refine ⟨⟨invariant, ActualResponseControls.direction_is_nonzero,
        ActualResponseControls.probe_is_nonzero⟩, ?_⟩
      rintro ⟨stiffness, response⟩
      exact notLondon stiffness response
  | qualifiedTransverseCorrectionNotExactEquality =>
      obtain ⟨order, invariant, response, notEqual⟩ :=
        ActualResponseControls.nonzero_transverse_corrections_preserve_gauge_invariance_and_screening
      exact ⟨⟨order, invariant, response⟩, notEqual⟩
  | asymptoticOrderNotSelectedFiniteErrorBar =>
      obtain ⟨order, response, notBound⟩ :=
        ActualResponseControls.asymptotic_order_is_not_a_selected_finite_coupling_error_bar
      exact ⟨⟨order, response⟩, notBound⟩

theorem fidelity_certificate
    {T : NambuTypes}
    (context : SemanticContext T)
    (selfConsistentGap : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selfConsistentGap)
    (gaugePhaseFamily : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaugePhaseFamily)
    (wardIdentity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .wardIdentity)
    (gaugeInvariantMeissner : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaugeInvariantMeissner)
    (zeroMomentumCollective : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroMomentumCollective)
    (finiteMomentumDispersion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteMomentumDispersion)
    (quasiparticleChargeCloud : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiparticleChargeCloud)
    (coulombPlasmaShift : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coulombPlasmaShift)
    (approximationBoundary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .approximationBoundary)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | selfConsistentGap => exact selfConsistentGap
  | gaugePhaseFamily => exact gaugePhaseFamily
  | wardIdentity => exact wardIdentity
  | gaugeInvariantMeissner => exact gaugeInvariantMeissner
  | zeroMomentumCollective => exact zeroMomentumCollective
  | finiteMomentumDispersion => exact finiteMomentumDispersion
  | quasiparticleChargeCloud => exact quasiparticleChargeCloud
  | coulombPlasmaShift => exact coulombPlasmaShift
  | approximationBoundary => exact approximationBoundary

end Fidelity

end PhysicsLogic.Papers.Nambu1960
