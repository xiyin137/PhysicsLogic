import PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for GirvinMacDonaldPlatzman1986

Lowest-Landau-level projected density algebra, projected single-mode variational states, oscillator-strength energy bounds, long-wave incompressibility, numerical structure factors, magneto-rotons, and qualified experimental response remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986

open PhysicsLogic.Logic

namespace Fidelity

open MagnetoRotonFramework.Countermodels
open FiniteProjectedDensityAlgebraReadout
open FiniteProjectedSpectralReadout
open LowestLandauStructureProjectionReadout

def unprojectedResultDependencySteps : List StepId :=
  [.deriveUnprojectedSMADiagnosis, .stateFractionalHallSetup, .diagnoseUnprojectedSMA]

def projectedAlgebraFormulaDependencySteps : List StepId :=
  [.retainProjectedDensityAlgebraFormula, .deriveUnprojectedSMADiagnosis,
   .stateFractionalHallSetup, .diagnoseUnprojectedSMA, .constructProjectedSingleMode]

def projectedConstructionResultDependencySteps : List StepId :=
  [.deriveProjectedSingleModeConstruction, .deriveUnprojectedSMADiagnosis,
   .stateFractionalHallSetup, .diagnoseUnprojectedSMA, .constructProjectedSingleMode,
   .retainProjectedDensityAlgebraFormula]

def projectedEnergyRatioFormulaDependencySteps : List StepId :=
  [.retainProjectedEnergyRatioFormula, .deriveProjectedSingleModeConstruction,
   .deriveUnprojectedSMADiagnosis, .stateFractionalHallSetup, .diagnoseUnprojectedSMA,
   .constructProjectedSingleMode, .retainProjectedDensityAlgebraFormula,
   .calculateProjectedEnergy]

def variationalBoundDependencySteps : List StepId :=
  [.deriveVariationalBound, .deriveProjectedSingleModeConstruction,
   .deriveUnprojectedSMADiagnosis, .stateFractionalHallSetup, .diagnoseUnprojectedSMA,
   .constructProjectedSingleMode, .retainProjectedDensityAlgebraFormula,
   .calculateProjectedEnergy, .retainProjectedEnergyRatioFormula]

def gapConditionDependencySteps : List StepId :=
  [.deriveQualifiedGapCondition, .deriveVariationalBound,
   .deriveProjectedSingleModeConstruction, .deriveUnprojectedSMADiagnosis,
   .stateFractionalHallSetup, .diagnoseUnprojectedSMA, .constructProjectedSingleMode,
   .retainProjectedDensityAlgebraFormula, .calculateProjectedEnergy,
   .retainProjectedEnergyRatioFormula, .calculateLongWavelengthGapCondition]

def dispersionDependencySteps : List StepId :=
  [.deriveMagnetoRotonDispersion, .deriveQualifiedGapCondition, .deriveVariationalBound,
   .deriveProjectedSingleModeConstruction, .deriveUnprojectedSMADiagnosis,
   .stateFractionalHallSetup, .diagnoseUnprojectedSMA, .constructProjectedSingleMode,
   .retainProjectedDensityAlgebraFormula, .calculateProjectedEnergy,
   .retainProjectedEnergyRatioFormula, .calculateLongWavelengthGapCondition,
   .calculateStructureFactorDispersion]

def accuracyInterpretationDependencySteps : List StepId :=
  [.deriveAccuracyAndCrystalInterpretation, .deriveMagnetoRotonDispersion,
   .deriveQualifiedGapCondition, .deriveVariationalBound,
   .deriveProjectedSingleModeConstruction, .deriveUnprojectedSMADiagnosis,
   .stateFractionalHallSetup, .diagnoseUnprojectedSMA, .constructProjectedSingleMode,
   .retainProjectedDensityAlgebraFormula, .calculateProjectedEnergy,
   .retainProjectedEnergyRatioFormula, .calculateLongWavelengthGapCondition,
   .calculateStructureFactorDispersion, .calculateContinuityAndCrystalInterpretation]

def largeWaveVectorScopeDependencySteps : List StepId :=
  [.deriveLargeWaveVectorScope, .deriveAccuracyAndCrystalInterpretation,
   .deriveMagnetoRotonDispersion, .deriveQualifiedGapCondition, .deriveVariationalBound,
   .deriveProjectedSingleModeConstruction, .deriveUnprojectedSMADiagnosis,
   .stateFractionalHallSetup, .diagnoseUnprojectedSMA, .constructProjectedSingleMode,
   .retainProjectedDensityAlgebraFormula, .calculateProjectedEnergy,
   .retainProjectedEnergyRatioFormula, .calculateLongWavelengthGapCondition,
   .calculateStructureFactorDispersion, .calculateContinuityAndCrystalInterpretation,
   .calculateLargeWaveVectorLimit]

def experimentalScopeDependencySteps : List StepId :=
  [.deriveExperimentalScope, .deriveLargeWaveVectorScope,
   .deriveAccuracyAndCrystalInterpretation, .deriveMagnetoRotonDispersion,
   .deriveQualifiedGapCondition, .deriveVariationalBound,
   .deriveProjectedSingleModeConstruction, .deriveUnprojectedSMADiagnosis,
   .stateFractionalHallSetup, .diagnoseUnprojectedSMA, .constructProjectedSingleMode,
   .retainProjectedDensityAlgebraFormula, .calculateProjectedEnergy,
   .retainProjectedEnergyRatioFormula, .calculateLongWavelengthGapCondition,
   .calculateStructureFactorDispersion, .calculateContinuityAndCrystalInterpretation,
   .calculateLargeWaveVectorLimit, .calculateFiniteThicknessAndDisorder]

def responsePredictionsDependencySteps : List StepId :=
  [.deriveResponsePredictions, .deriveMagnetoRotonDispersion, .deriveQualifiedGapCondition,
   .deriveVariationalBound, .deriveProjectedSingleModeConstruction,
   .deriveUnprojectedSMADiagnosis, .stateFractionalHallSetup, .diagnoseUnprojectedSMA,
   .constructProjectedSingleMode, .retainProjectedDensityAlgebraFormula,
   .calculateProjectedEnergy, .retainProjectedEnergyRatioFormula,
   .calculateLongWavelengthGapCondition, .calculateStructureFactorDispersion,
   .calculateLinearResponse]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveVariationalBound, .deriveProjectedSingleModeConstruction,
   .deriveUnprojectedSMADiagnosis, .stateFractionalHallSetup, .diagnoseUnprojectedSMA,
   .constructProjectedSingleMode, .retainProjectedDensityAlgebraFormula,
   .calculateProjectedEnergy, .retainProjectedEnergyRatioFormula, .deriveQualifiedGapCondition,
   .calculateLongWavelengthGapCondition, .deriveMagnetoRotonDispersion,
   .calculateStructureFactorDispersion, .deriveAccuracyAndCrystalInterpretation,
   .calculateContinuityAndCrystalInterpretation, .deriveLargeWaveVectorScope,
   .calculateLargeWaveVectorLimit, .deriveExperimentalScope,
   .calculateFiniteThicknessAndDisorder, .deriveResponsePredictions, .calculateLinearResponse]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .setup, expectedSteps := [.stateFractionalHallSetup] },
   { claim := .unprojectedDiagnosis, expectedSteps := [.diagnoseUnprojectedSMA] },
   { claim := .unprojectedResult, expectedSteps := unprojectedResultDependencySteps },
   { claim := .projectedConstruction, expectedSteps := [.constructProjectedSingleMode] },
   { claim := .projectedAlgebraFormula, expectedSteps := projectedAlgebraFormulaDependencySteps },
   { claim := .projectedConstructionResult, expectedSteps := projectedConstructionResultDependencySteps },
   { claim := .projectedEnergy, expectedSteps := [.calculateProjectedEnergy] },
   { claim := .projectedEnergyRatioFormula, expectedSteps := projectedEnergyRatioFormulaDependencySteps },
   { claim := .variationalBound, expectedSteps := variationalBoundDependencySteps },
   { claim := .gapCalculation, expectedSteps := [.calculateLongWavelengthGapCondition] },
   { claim := .gapCondition, expectedSteps := gapConditionDependencySteps },
   { claim := .numericalCalculation, expectedSteps := [.calculateStructureFactorDispersion] },
   { claim := .dispersion, expectedSteps := dispersionDependencySteps },
   { claim := .accuracyCalculation, expectedSteps := [.calculateContinuityAndCrystalInterpretation] },
   { claim := .accuracyInterpretation, expectedSteps := accuracyInterpretationDependencySteps },
   { claim := .largeWaveVectorCalculation, expectedSteps := [.calculateLargeWaveVectorLimit] },
   { claim := .largeWaveVectorScope, expectedSteps := largeWaveVectorScopeDependencySteps },
   { claim := .experimentalCalculation, expectedSteps := [.calculateFiniteThicknessAndDisorder] },
   { claim := .experimentalScope, expectedSteps := experimentalScopeDependencySteps },
   { claim := .responseCalculation, expectedSteps := [.calculateLinearResponse] },
   { claim := .responsePredictions, expectedSteps := responsePredictionsDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .setup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .unprojectedDiagnosis,
     expectedStatuses := [.paperDerivation] },
   { claim := .unprojectedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .projectedConstruction,
     expectedStatuses := [.paperDerivation] },
   { claim := .projectedAlgebraFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .projectedConstructionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .projectedEnergy,
     expectedStatuses := [.paperDerivation] },
   { claim := .projectedEnergyRatioFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .variationalBound,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .gapCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .gapCondition,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .numericalCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dispersion,
     expectedStatuses := [.controlledApproximation, .interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .accuracyCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .accuracyInterpretation,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .largeWaveVectorCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .largeWaveVectorScope,
     expectedStatuses := [.controlledApproximation, .interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .experimentalCalculation,
     expectedStatuses := [.openObligation] },
   { claim := .experimentalScope,
     expectedStatuses := [.openObligation, .controlledApproximation, .interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .responseCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .responsePredictions,
     expectedStatuses := [.controlledApproximation, .interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .completeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .projectedVariationalBound, expectedRoutes := [] },
   { route := .longWavelengthGapCondition, expectedRoutes := [.projectedVariationalBound] },
   { route := .magnetoRotonDispersion, expectedRoutes := [.longWavelengthGapCondition] },
   { route := .accuracyAndCrystalInterpretation, expectedRoutes := [.magnetoRotonDispersion] },
   { route := .largeWaveVectorScope, expectedRoutes := [.accuracyAndCrystalInterpretation] },
   { route := .finiteThicknessAndDisorder, expectedRoutes := [.largeWaveVectorScope] },
   { route := .linearResponse, expectedRoutes := [.magnetoRotonDispersion] },
   { route := .completeScopedResult, expectedRoutes := [.projectedVariationalBound, .longWavelengthGapCondition, .magnetoRotonDispersion, .accuracyAndCrystalInterpretation, .largeWaveVectorScope, .finiteThicknessAndDisorder, .linearResponse] }]

inductive BoundaryId where
  | vacuousDiagnosisNotFractionalHallSetup
  | vacuousConstructionNotProjectedState
  | vacuousEnergyCalculationNotProjectedEnergy
  | vacuousGapCalculationNotGapResult
  | vacuousResponseCalculationNotResponsePrediction
  | namedProjectedAlgebraNotEquationFourThirteen
  | namedProjectedEnergyNotEquationFourNineteen
  | commutingDensityOperatorsNotProjectedSourceAlgebra
  | reversedDensityOrderNotSourceCommutator
  | collinearMomentaNotNonzeroProjectedCommutator
  | unprojectedStructureNotProjectedStructure
  | filledLandauLevelNotPositiveProjectedResponse
  | reportedMomentsNotNonnegativeSpectralWeights
  | zeroStructureFactorNotVariationalQuotient
  | exactFirstMomentNotLowestExcitation
  | densityDarkLowestModeNotResponseCoupled
  | ninetyEightPercentStrengthNotSingleModeSaturation
  | exactCollectiveEnergyNotSingleModeSaturation
  | staticWeightFractionNotOscillatorStrengthFraction
  | quarticVisibleResponseNotUniformSectorGap
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .vacuousDiagnosisNotFractionalHallSetup =>
      PaperFidelity.Separates
        (UnprojectedSMADiagnosisAt missingMagnetoRotonRoute)
        (HasFractionalHallSetupAt missingMagnetoRotonRoute)
  | .vacuousConstructionNotProjectedState =>
      PaperFidelity.Separates
        (ProjectedSingleModeConstructionAt missingMagnetoRotonRoute)
        (HasProjectedSingleModeResultAt missingMagnetoRotonRoute)
  | .vacuousEnergyCalculationNotProjectedEnergy =>
      PaperFidelity.Separates
        (ProjectedEnergyCalculationAt missingMagnetoRotonRoute)
        (HasProjectedEnergyResultAt missingMagnetoRotonRoute)
  | .vacuousGapCalculationNotGapResult =>
      PaperFidelity.Separates
        (LongWavelengthGapCalculationAt missingMagnetoRotonRoute)
        (HasQualifiedGapConditionResultAt missingMagnetoRotonRoute)
  | .vacuousResponseCalculationNotResponsePrediction =>
      PaperFidelity.Separates
        (LinearResponseCalculationAt missingMagnetoRotonRoute)
        (HasResponsePredictionsResultAt missingMagnetoRotonRoute)
  | .namedProjectedAlgebraNotEquationFourThirteen =>
      PaperFidelity.Separates
        (hasNamedClosedProjectedDensityAlgebra wrongEquationFourThirteenModel)
        (realizesEquationFourThirteen wrongEquationFourThirteenModel)
  | .namedProjectedEnergyNotEquationFourNineteen =>
      PaperFidelity.Separates
        (hasNamedProjectedEnergyRatio wrongEquationFourNineteenModel)
        (realizesEquationFourNineteen wrongEquationFourNineteenModel)
  | .commutingDensityOperatorsNotProjectedSourceAlgebra =>
      PaperFidelity.Separates
        (projectedDensityMatrixCommutator
          commutingProjectedDensityReadout.firstDensity
            commutingProjectedDensityReadout.secondDensity = 0)
        commutingProjectedDensityReadout.SourceProjectedDensityAlgebraAt
  | .reversedDensityOrderNotSourceCommutator =>
      PaperFidelity.Separates
        (projectedDensitySourceCoefficient
          reversedProjectedDensityReadout.firstMomentum
            reversedProjectedDensityReadout.secondMomentum ≠ 0)
        reversedProjectedDensityReadout.SourceProjectedDensityAlgebraAt
  | .collinearMomentaNotNonzeroProjectedCommutator =>
      PaperFidelity.Separates
        ((1 : Complex) ≠ 0 ∧ (2 : Complex) ≠ 0)
        (projectedDensitySourceCoefficient 1 2 ≠ 0)
  | .unprojectedStructureNotProjectedStructure =>
      PaperFidelity.Separates
        (0 < unprojectedStructureMistakenForProjectedReadout.ordinaryStructureFactor ∧
          unprojectedStructureMistakenForProjectedReadout.projectedStructureFactor =
            unprojectedStructureMistakenForProjectedReadout.ordinaryStructureFactor)
        unprojectedStructureMistakenForProjectedReadout.SourceCyclotronSubtractionAt
  | .filledLandauLevelNotPositiveProjectedResponse =>
      PaperFidelity.Separates
        (filledLandauLevelProjectionReadout.SourceCyclotronSubtractionAt ∧
          filledLandauLevelProjectionReadout.projectedStructureFactor = 0)
        filledLandauLevelProjectionReadout.PositiveProjectedDensityResponseAt
  | .reportedMomentsNotNonnegativeSpectralWeights =>
      PaperFidelity.Separates
        (0 < negativeSpectralWeightReadout.reportedStructureFactor ∧
          0 < negativeSpectralWeightReadout.reportedOscillatorStrength)
        negativeSpectralWeightReadout.SourcePositiveSpectralDomainAt
  | .zeroStructureFactorNotVariationalQuotient =>
      PaperFidelity.Separates
        (zeroStructureFactorReadout.reportedStructureFactor = 0 ∧
          zeroStructureFactorReadout.reportedOscillatorStrength = 0)
        zeroStructureFactorReadout.SourceProjectedVariationalQuotientAt
  | .exactFirstMomentNotLowestExcitation =>
      PaperFidelity.Separates
        (physicalProjectedDensitySpectrum.SourceSpectralMomentRepresentationAt ∧
          physicalProjectedDensitySpectrum.reportedFirstMoment = 2)
        (physicalProjectedDensitySpectrum.reportedFirstMoment =
          physicalProjectedDensitySpectrum.excitationEnergy
            physicalProjectedDensitySpectrum.lowestExcitationIndex)
  | .densityDarkLowestModeNotResponseCoupled =>
      PaperFidelity.Separates
        (physicalProjectedDensitySpectrum.SourceSpectralMomentRepresentationAt ∧
          physicalProjectedDensitySpectrum.spectralWeight
            physicalProjectedDensitySpectrum.lowestExcitationIndex = 0)
        physicalProjectedDensitySpectrum.DensityCouplesToLowestExcitationAt
  | .ninetyEightPercentStrengthNotSingleModeSaturation =>
      PaperFidelity.Separates
        (physicalProjectedDensitySpectrum.SourceSpectralMomentRepresentationAt ∧
          physicalProjectedDensitySpectrum.reportedOscillatorStrengthFraction =
            98 / 100)
        physicalProjectedDensitySpectrum.SingleModeOscillatorStrengthSaturationAt
  | .exactCollectiveEnergyNotSingleModeSaturation =>
      PaperFidelity.Separates
        (physicalProjectedDensitySpectrum.reportedFirstMoment =
          physicalProjectedDensitySpectrum.excitationEnergy
            physicalProjectedDensitySpectrum.selectedCollectiveIndex)
        physicalProjectedDensitySpectrum.SingleModeOscillatorStrengthSaturationAt
  | .staticWeightFractionNotOscillatorStrengthFraction =>
      PaperFidelity.Separates
        (unequalEnergyProjectedSpectrum.SourceSpectralMomentRepresentationAt ∧
          unequalEnergyProjectedSpectrum.spectralWeight
              unequalEnergyProjectedSpectrum.selectedCollectiveIndex /
            unequalEnergyProjectedSpectrum.reportedStructureFactor = 49 / 50)
        (unequalEnergyProjectedSpectrum.spectralWeight
              unequalEnergyProjectedSpectrum.selectedCollectiveIndex /
            unequalEnergyProjectedSpectrum.reportedStructureFactor =
          unequalEnergyProjectedSpectrum.reportedOscillatorStrengthFraction)
  | .quarticVisibleResponseNotUniformSectorGap =>
      PaperFidelity.Separates
        ((gaplessDarkProjectedSpectrum (1 / 2)).SourceSpectralMomentRepresentationAt ∧
          (gaplessDarkProjectedSpectrum (1 / 2)).SourceQuarticVisibleResponseAt
            (1 / 2) ∧
          (gaplessDarkProjectedSpectrum (1 / 2)).reportedFirstMoment = 2)
        ((1 : Rat) ≤
          (gaplessDarkProjectedSpectrum (1 / 2)).excitationEnergy
            (gaplessDarkProjectedSpectrum (1 / 2)).lowestExcitationIndex)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | vacuousDiagnosisNotFractionalHallSetup =>
      have witness := vacuous_gmp_calculations_do_not_establish_the_physics
      rcases witness with ⟨diagnosis, construction, energy, gap,
        structureFactor, backflow, large, disorder, response,
        noSetup, noDiagnosis, noConstruction, noEnergy, noGap,
        noDispersion, noAccuracy, noLarge, noExperiment,
        noResponse, noBound, noEstablishedDispersion,
        noEstablishedScope, noEstablishedResponse, noComplete⟩
      exact ⟨diagnosis, noSetup⟩
  | vacuousConstructionNotProjectedState =>
      have witness := vacuous_gmp_calculations_do_not_establish_the_physics
      rcases witness with ⟨diagnosis, construction, energy, gap,
        structureFactor, backflow, large, disorder, response,
        noSetup, noDiagnosis, noConstruction, noEnergy, noGap,
        noDispersion, noAccuracy, noLarge, noExperiment,
        noResponse, noBound, noEstablishedDispersion,
        noEstablishedScope, noEstablishedResponse, noComplete⟩
      exact ⟨construction, noConstruction⟩
  | vacuousEnergyCalculationNotProjectedEnergy =>
      have witness := vacuous_gmp_calculations_do_not_establish_the_physics
      rcases witness with ⟨diagnosis, construction, energy, gap,
        structureFactor, backflow, large, disorder, response,
        noSetup, noDiagnosis, noConstruction, noEnergy, noGap,
        noDispersion, noAccuracy, noLarge, noExperiment,
        noResponse, noBound, noEstablishedDispersion,
        noEstablishedScope, noEstablishedResponse, noComplete⟩
      exact ⟨energy, noEnergy⟩
  | vacuousGapCalculationNotGapResult =>
      have witness := vacuous_gmp_calculations_do_not_establish_the_physics
      rcases witness with ⟨diagnosis, construction, energy, gap,
        structureFactor, backflow, large, disorder, response,
        noSetup, noDiagnosis, noConstruction, noEnergy, noGap,
        noDispersion, noAccuracy, noLarge, noExperiment,
        noResponse, noBound, noEstablishedDispersion,
        noEstablishedScope, noEstablishedResponse, noComplete⟩
      exact ⟨gap, noGap⟩
  | vacuousResponseCalculationNotResponsePrediction =>
      have witness := vacuous_gmp_calculations_do_not_establish_the_physics
      rcases witness with ⟨diagnosis, construction, energy, gap,
        structureFactor, backflow, large, disorder, response,
        noSetup, noDiagnosis, noConstruction, noEnergy, noGap,
        noDispersion, noAccuracy, noLarge, noExperiment,
        noResponse, noBound, noEstablishedDispersion,
        noEstablishedScope, noEstablishedResponse, noComplete⟩
      exact ⟨response, noResponse⟩
  | namedProjectedAlgebraNotEquationFourThirteen =>
      exact named_projected_density_algebra_does_not_supply_equation_four_thirteen
  | namedProjectedEnergyNotEquationFourNineteen =>
      exact named_projected_energy_ratio_does_not_supply_equation_four_nineteen
  | commutingDensityOperatorsNotProjectedSourceAlgebra =>
      exact commuting_density_operators_do_not_realize_projected_source_algebra
  | reversedDensityOrderNotSourceCommutator =>
      refine ⟨?_, reversing_projected_density_order_changes_the_source_commutator_sign⟩
      rw [reversedProjectedDensityReadout,
        physicalProjectedDensityAlgebraReadout,
        perpendicular_momenta_have_nonzero_source_commutator_coefficient]
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  | collinearMomentaNotNonzeroProjectedCommutator =>
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [collinear_momenta_have_zero_projected_density_commutator_coefficient]
      exact not_not.mpr rfl
  | unprojectedStructureNotProjectedStructure =>
      obtain ⟨positive, mistaken, notProjected⟩ :=
        unprojected_structure_factor_is_not_the_projected_structure_factor
      exact ⟨⟨positive, mistaken⟩, notProjected⟩
  | filledLandauLevelNotPositiveProjectedResponse =>
      obtain ⟨subtraction, zero, notPositive⟩ :=
        filled_landau_level_has_no_positive_projected_density_response
      exact ⟨⟨subtraction, zero⟩, notPositive⟩
  | reportedMomentsNotNonnegativeSpectralWeights =>
      obtain ⟨positiveStructure, positiveStrength, notDomain⟩ :=
        positive_reported_moments_do_not_supply_nonnegative_spectral_weights
      exact ⟨⟨positiveStructure, positiveStrength⟩, notDomain⟩
  | zeroStructureFactorNotVariationalQuotient =>
      obtain ⟨zeroStructure, zeroStrength, notQuotient⟩ :=
        zero_density_response_does_not_define_a_projected_energy_quotient
      exact ⟨⟨zeroStructure, zeroStrength⟩, notQuotient⟩
  | exactFirstMomentNotLowestExcitation =>
      obtain ⟨source, firstMoment, _, notLowest⟩ :=
        exact_first_moment_need_not_equal_lowest_sector_excitation
      exact ⟨⟨source, firstMoment⟩, notLowest⟩
  | densityDarkLowestModeNotResponseCoupled =>
      obtain ⟨source, dark, _, notCoupled⟩ :=
        density_dark_lowest_excitation_evades_projected_response
      exact ⟨⟨source, dark⟩, notCoupled⟩
  | ninetyEightPercentStrengthNotSingleModeSaturation =>
      obtain ⟨source, concentration, notSaturated⟩ :=
        ninety_eight_percent_strength_does_not_saturate_single_mode
      exact ⟨⟨source, concentration⟩, notSaturated⟩
  | exactCollectiveEnergyNotSingleModeSaturation =>
      exact exact_collective_energy_does_not_imply_single_mode_saturation
  | staticWeightFractionNotOscillatorStrengthFraction =>
      obtain ⟨source, staticFraction, _, notOscillatorFraction⟩ :=
        static_spectral_weight_is_not_oscillator_strength_fraction
      exact ⟨⟨source, staticFraction⟩, notOscillatorFraction⟩
  | quarticVisibleResponseNotUniformSectorGap =>
      refine ⟨⟨gapless_dark_spectrum_realizes_source_spectral_representation
          (by norm_num) (by norm_num), ⟨rfl, rfl⟩, rfl⟩, ?_⟩
      norm_num [gaplessDarkProjectedSpectrum]

theorem fidelity_certificate
    {T : GMPTypes}
    (context : SemanticContext T)
    (projectedVariationalBound : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .projectedVariationalBound)
    (longWavelengthGapCondition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWavelengthGapCondition)
    (magnetoRotonDispersion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magnetoRotonDispersion)
    (accuracyAndCrystalInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAndCrystalInterpretation)
    (largeWaveVectorScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeWaveVectorScope)
    (finiteThicknessAndDisorder : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteThicknessAndDisorder)
    (linearResponse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearResponse)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | projectedVariationalBound => exact projectedVariationalBound
  | longWavelengthGapCondition => exact longWavelengthGapCondition
  | magnetoRotonDispersion => exact magnetoRotonDispersion
  | accuracyAndCrystalInterpretation => exact accuracyAndCrystalInterpretation
  | largeWaveVectorScope => exact largeWaveVectorScope
  | finiteThicknessAndDisorder => exact finiteThicknessAndDisorder
  | linearResponse => exact linearResponse
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986
