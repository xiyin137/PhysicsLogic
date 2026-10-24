import PhysicsLogic.Papers.LeeYang1952.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Lee and Yang 1952

Finite partition polynomials, infinite-volume singularities, accumulation of
zeros, the circle theorem, phase-transition existence, and imported exact
results are separate logical ingredients.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LeeYang1952

open PhysicsLogic.Logic

namespace Fidelity

def thermodynamicLimitDependencySteps : List StepId :=
  [.deriveLimitResult, .stateFiniteSetup, .stateFiniteFormula,
    .supplyLimitCalculation]

def finitePositiveActivityZeroDependencySteps : List StepId :=
  [.deriveFiniteNoPositiveZero, .stateFiniteSetup, .stateFiniteFormula]

def zeroFreeAnalyticityDependencySteps : List StepId :=
  [.deriveAnalyticPhase, .stateZeroFreeRegion, .supplyAnalyticityCalculation,
    .stateSinglePhaseBridge]

def zeroAccumulationDependencySteps : List StepId :=
  [.deriveZeroAccumulation, .stateSelectedTransition,
    .supplyTransitionLocalization]

def singularPhaseBoundaryDependencySteps : List StepId :=
  [.deriveSingularPhaseBoundary, .stateSelectedTransition,
    .deriveZeroAccumulation, .supplyTransitionLocalization,
    .stateAccumulationBridge, .statePhaseBridge]

def circleTheoremDependencySteps : List StepId :=
  [.deriveCircleZeros, .stateFerromagneticSetup, .supplyCircleCalculation]

def circleLocalizationDependencySteps : List StepId :=
  [.deriveCircleLocalization, .supplyTransitionLocalization,
    .stateFerromagneticSetup, .supplyCircleCalculation,
    .supplyCircleAccumulation, .supplyCircleIntersection]

def oneDimensionalCircleZeroDependencySteps : List StepId :=
  [.deriveOneDimensionalCircleZeros, .supplyCircleCalculation,
    .stateOneDimensionalFerromagneticSetup]

def oneDimensionalNoTransitionDependencySteps : List StepId :=
  [.deriveOneDimensionalConclusion,
    .supplyOneDimensionalTransitionLocalization] ++
    oneDimensionalCircleZeroDependencySteps ++
    [.supplyOneDimensionalCalculation]

def twoDimensionalTransitionDependencySteps : List StepId :=
  [.deriveTwoDimensionalResult, .stateLowTemperatureSetup,
    .deriveTransitionDictionary, .supplyDictionaryCalculation,
    .supplyTwoDimensionalCalculation, .stateTwoDimensionalMicroscopicSetup,
    .supplyTwoDimensionalMagnetizationLimit, .supplyTwoDimensionalAngularCalculation,
    .stateSpontaneousDiscontinuityPhaseBridge]

def twoDimensionalAccumulationDependencySteps : List StepId :=
  [.deriveTwoDimensionalAccumulation] ++
    twoDimensionalTransitionDependencySteps ++
    [.supplyTransitionLocalization, .stateUnitPositive]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .finiteSetup, expectedSteps := [.stateFiniteSetup] },
   { claim := .finiteFormula, expectedSteps := [.stateFiniteFormula] },
   { claim := .finiteNoPositiveZero,
     expectedSteps := finitePositiveActivityZeroDependencySteps },
   { claim := .limitCalculation, expectedSteps := [.supplyLimitCalculation] },
   { claim := .limitResult,
     expectedSteps := thermodynamicLimitDependencySteps },
   { claim := .zeroFreeRegion, expectedSteps := [.stateZeroFreeRegion] },
   { claim := .analyticityCalculation,
     expectedSteps := [.supplyAnalyticityCalculation] },
   { claim := .singlePhaseBridge,
     expectedSteps := [.stateSinglePhaseBridge] },
   { claim := .analyticPhase,
     expectedSteps := zeroFreeAnalyticityDependencySteps },
   { claim := .selectedTransition,
     expectedSteps := [.stateSelectedTransition] },
   { claim := .transitionLocalization,
     expectedSteps := [.supplyTransitionLocalization] },
   { claim := .zeroAccumulation,
     expectedSteps := zeroAccumulationDependencySteps },
   { claim := .accumulationBridge,
     expectedSteps := [.stateAccumulationBridge] },
   { claim := .phaseBridge, expectedSteps := [.statePhaseBridge] },
   { claim := .singularPhaseBoundary,
     expectedSteps := singularPhaseBoundaryDependencySteps },
   { claim := .discontinuityCalculation,
     expectedSteps := [.supplyDiscontinuityCalculation] },
   { claim := .transitionDiscontinuity,
     expectedSteps := [.deriveTransitionDiscontinuity,
       .stateSelectedTransition, .supplyDiscontinuityCalculation] },
   { claim := .dictionaryCalculation,
     expectedSteps := [.supplyDictionaryCalculation] },
   { claim := .predictionDictionary,
     expectedSteps := [.derivePredictionDictionary,
       .supplyDictionaryCalculation] },
   { claim := .transitionDictionary,
     expectedSteps := [.deriveTransitionDictionary,
       .supplyDictionaryCalculation] },
   { claim := .ferromagneticSetup,
     expectedSteps := [.stateFerromagneticSetup] },
   { claim := .circleCalculation,
     expectedSteps := [.supplyCircleCalculation] },
   { claim := .circleZeros,
     expectedSteps := circleTheoremDependencySteps },
   { claim := .circleAccumulation,
     expectedSteps := [.supplyCircleAccumulation] },
   { claim := .circleIntersection,
     expectedSteps := [.supplyCircleIntersection] },
   { claim := .circleLocalization,
     expectedSteps := circleLocalizationDependencySteps },
   { claim := .oneDimensionalFerromagneticSetup,
     expectedSteps := [.stateOneDimensionalFerromagneticSetup] },
   { claim := .oneDimensionalCircleZeros,
     expectedSteps := oneDimensionalCircleZeroDependencySteps },
   { claim := .oneDimensionalTransitionLocalization,
     expectedSteps := [.supplyOneDimensionalTransitionLocalization] },
   { claim := .oneDimensionalCalculation,
     expectedSteps := [.supplyOneDimensionalCalculation] },
   { claim := .oneDimensionalConclusion,
     expectedSteps := oneDimensionalNoTransitionDependencySteps },
   { claim := .lowTemperatureSetup,
     expectedSteps := [.stateLowTemperatureSetup] },
   { claim := .twoDimensionalCalculation,
     expectedSteps := [.supplyTwoDimensionalCalculation] },
   { claim := .twoDimensionalMicroscopicSetup,
     expectedSteps := [.stateTwoDimensionalMicroscopicSetup] },
   { claim := .twoDimensionalMagnetizationLimit,
     expectedSteps := [.supplyTwoDimensionalMagnetizationLimit] },
   { claim := .twoDimensionalAngularCalculation,
     expectedSteps := [.supplyTwoDimensionalAngularCalculation] },
   { claim := .spontaneousDiscontinuityPhaseBridge,
     expectedSteps := [.stateSpontaneousDiscontinuityPhaseBridge] },
   { claim := .twoDimensionalResult,
     expectedSteps := twoDimensionalTransitionDependencySteps },
   { claim := .unitPositive, expectedSteps := [.stateUnitPositive] },
   { claim := .twoDimensionalAccumulation,
     expectedSteps := twoDimensionalAccumulationDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult,
     expectedSteps := [.deriveScopeResult, .stateScopeAssessment] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .finiteSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .finiteFormula, expectedStatuses := [.physicalPrinciple] },
   { claim := .finiteNoPositiveZero,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .limitCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .limitResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .zeroFreeRegion, expectedStatuses := [.physicalPrinciple] },
   { claim := .analyticityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .singlePhaseBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .analyticPhase,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .selectedTransition,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .transitionLocalization,
     expectedStatuses := [.paperDerivation] },
   { claim := .zeroAccumulation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .accumulationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .phaseBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .singularPhaseBoundary,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
       .paperDerivation] },
   { claim := .discontinuityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .transitionDiscontinuity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .dictionaryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .predictionDictionary,
     expectedStatuses := [.paperDerivation] },
   { claim := .transitionDictionary,
     expectedStatuses := [.interpretiveInference, .paperDerivation] },
   { claim := .ferromagneticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .circleCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .circleZeros,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .circleAccumulation,
     expectedStatuses := [.paperDerivation] },
   { claim := .circleIntersection,
     expectedStatuses := [.paperDerivation] },
   { claim := .circleLocalization,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .oneDimensionalFerromagneticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .oneDimensionalCircleZeros,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .oneDimensionalTransitionLocalization,
     expectedStatuses := [.paperDerivation] },
   { claim := .oneDimensionalCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .oneDimensionalConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .lowTemperatureSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .twoDimensionalCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .twoDimensionalMicroscopicSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .twoDimensionalMagnetizationLimit,
     expectedStatuses := [.paperDerivation] },
   { claim := .twoDimensionalAngularCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .spontaneousDiscontinuityPhaseBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .twoDimensionalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .interpretiveInference, .importedResult] },
   { claim := .unitPositive, expectedStatuses := [.definition] },
   { claim := .twoDimensionalAccumulation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .interpretiveInference, .importedResult, .definition] },
   { claim := .scopeAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .scopeResult,
     expectedStatuses := [.openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .thermodynamicLimit, expectedRoutes := [] },
   { route := .zeroFreeAnalyticity, expectedRoutes := [] },
   { route := .transitionZeros, expectedRoutes := [] },
   { route := .modelDictionary, expectedRoutes := [] },
   { route := .circleTheorem, expectedRoutes := [] },
   { route := .circleLocalization,
     expectedRoutes := [.transitionZeros, .circleTheorem] },
   { route := .oneDimensionalModel,
     expectedRoutes := [.circleTheorem] },
   { route := .twoDimensionalModel,
     expectedRoutes := [.modelDictionary, .transitionZeros] },
   { route := .scope, expectedRoutes := [] }]

open LeeYangFramework.Countermodels

inductive BoundaryId where
  | positiveCoefficientDataNotPrintedFinitePartitionEquations
  | positiveCoefficientDataNotGrandPartitionPolynomialValue
  | positiveActivityLabelNotPositiveActivityValue
  | selectedCircleRootNotAllPolynomialRootsOnCircle
  | vacuousCircleClaimNotActualFinitePartitionRoot
  | circleLocationNotAccumulationAtPhysicalPoint
  | circleLocationNotPositiveRealZero
  | possibleTransitionLocalizationNotActualTransition
  | equivalentDescriptionsNotFirstDescriptionTransition
  | equivalentDescriptionsNotSecondDescriptionTransition
  | finiteRegularityNotRegularThermodynamicLimit
  | zeroAccumulationNotPhysicalTransition
  | zeroFactorCircleNotStrictGap
  | nonferromagneticRootNotFerromagneticGap
  | realRootFormulaNotUnitCircle
  | fixedTemperatureGapNotTemperatureUniformGap
  | zeroFieldNotUnitGasFugacity
  | normalizedCircleNotUnitFugacityCircle
  | microscopicDictionaryNotEqualPartitionFunctions
  | spinValueNotOccupationWithoutComplement
  | arbitraryLatticeNotUniformFugacity
  | normalizedSpinPolynomialNotUnscaledGasPolynomial
  | labelledIntegralNotSectorCoefficient
  | nonnegativeBondNotStrictlyContractive
  | couplingSignNotThermalWeightBound
  | netAttractionNotEveryPairAttractive
  | zeroFieldValueNotOneSidedContinuity
  | densityJumpNotFullMagnetizationJump
  | rootDensityNormalizationNotReciprocal
  | criticalAmplitudeNotDistinctPhaseDensities
  | positiveActivityNotZeroField
  | positiveFieldLimitNotOppositeSide
  | oddResponseNotSpontaneousMagnetization
  | symmetricEnsembleNotInvariantIndividualState
  | uniformCouplingsNotSquareAdjacency
  | growingStripNotTwoDimensionalExhaustion
  | squareGeometryNotMatchedThermodynamicReadout
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .uniformCouplingsNotSquareAdjacency =>
      PaperFidelity.Separates
        (SquareLattice.Countermodels.extraDiagonal.PhysicalDomain ∧
          ∀ bond ∈ SquareLattice.Countermodels.extraDiagonal.bonds,
            SquareLattice.Countermodels.extraDiagonal.bondEnergy bond = 1)
        (SquareLattice.Countermodels.threeByThree.MatchesBonds SquareLattice.Countermodels.extraDiagonal)
  | .growingStripNotTwoDimensionalExhaustion =>
      PaperFidelity.Separates
        (SquareLattice.Countermodels.stripFamily.PhysicalDomain ∧
          ∀ size, (SquareLattice.Countermodels.stripGeometry size).MatchesBonds
            (SquareLattice.Countermodels.stripFamily.baseModel size))
        (SquareLattice.TwoDimensionalExhaustion SquareLattice.Countermodels.stripFamily
          SquareLattice.Countermodels.stripGeometry)
  | .squareGeometryNotMatchedThermodynamicReadout =>
      PaperFidelity.Separates
        (SquareLattice.Countermodels.squareFamily.PhysicalDomain ∧
          SquareLattice.TwoDimensionalExhaustion SquareLattice.Countermodels.squareFamily
            SquareLattice.Countermodels.squareGeometry)
        (Coexistence.ThermodynamicMagnetizationCalculation SquareLattice.Countermodels.squareFamily
          SquareLattice.Countermodels.unmatchedMagnetization)
  | .positiveFieldLimitNotOppositeSide =>
      PaperFidelity.Separates
        (Coexistence.PositiveFieldMagnetizationCalculation Coexistence.Countermodels.unmatchedSides ∧
          ∀ field, |Coexistence.Countermodels.unmatchedSides.magnetization field| ≤ 1 / 2)
        (Coexistence.OneSidedMagnetizationCalculation Coexistence.Countermodels.unmatchedSides)
  | .oddResponseNotSpontaneousMagnetization =>
      PaperFidelity.Separates
        (Coexistence.OddMagnetizationAwayFromZero Coexistence.Countermodels.boundedOddResponse ∧
          (∀ field, |Coexistence.Countermodels.boundedOddResponse.magnetization field| < 1) ∧
          Coexistence.Countermodels.boundedOddResponse.magnetization 1 = 1 / 2 ∧
          Coexistence.OneSidedMagnetizationCalculation Coexistence.Countermodels.boundedOddResponse)
        (0 < Coexistence.Countermodels.boundedOddResponse.spontaneous)
  | .symmetricEnsembleNotInvariantIndividualState =>
      PaperFidelity.Separates
        (SpinReversal.Countermodels.coupledPair.PhysicalDomain ∧
          SpinReversal.Countermodels.coupledPair.magnetization = 0 ∧
          SpinGasDictionary.FiniteModel.spinSum (fun _ : Fin 2 => true) = 2)
        (SpinGasDictionary.configurationEquivalence (fun _ : Fin 2 => true) = (fun _ => true))
  | .positiveActivityNotZeroField =>
      PaperFidelity.Separates
        (0 < Coexistence.normalizedActivity 3 1)
        (Coexistence.normalizedActivity 3 1 = 1)
  | .zeroFieldValueNotOneSidedContinuity =>
      PaperFidelity.Separates
        (Coexistence.Countermodels.ordered.magnetization 0 = 0 ∧
          Coexistence.OneSidedMagnetizationCalculation Coexistence.Countermodels.ordered)
        (ContinuousAt Coexistence.Countermodels.ordered.magnetization 0)
  | .densityJumpNotFullMagnetizationJump =>
      PaperFidelity.Separates
        (Coexistence.DensityCoexistenceLimits Coexistence.Countermodels.ordered ∧
          Coexistence.gasDensity Coexistence.Countermodels.ordered = 1 / 4 ∧
          Coexistence.liquidDensity Coexistence.Countermodels.ordered = 3 / 4)
        (Coexistence.liquidDensity Coexistence.Countermodels.ordered -
          Coexistence.gasDensity Coexistence.Countermodels.ordered =
            2 * Coexistence.Countermodels.ordered.spontaneous)
  | .rootDensityNormalizationNotReciprocal =>
      PaperFidelity.Separates
        (0 < Coexistence.Countermodels.ordered.spontaneous ∧
          Coexistence.Countermodels.ordered.spontaneous =
            2 * Real.pi * Coexistence.Countermodels.ordered.angularRootDensity 0)
        (Coexistence.Countermodels.ordered.spontaneous =
          Coexistence.Countermodels.ordered.angularRootDensity 0 / (2 * Real.pi))
  | .criticalAmplitudeNotDistinctPhaseDensities =>
      PaperFidelity.Separates
        (Coexistence.Equation47Calculation (Real.sqrt 2 - 1) Coexistence.Countermodels.critical.spontaneous ∧
          Coexistence.OneSidedMagnetizationCalculation Coexistence.Countermodels.critical ∧
          Coexistence.gasDensity Coexistence.Countermodels.critical =
            Coexistence.liquidDensity Coexistence.Countermodels.critical)
        (0 < Coexistence.Countermodels.critical.spontaneous)
  | .nonnegativeBondNotStrictlyContractive =>
      PaperFidelity.Separates
        (FerromagneticCircle.Countermodels.zeroBond.PhysicalDomain ∧
          FerromagneticCircle.FerromagneticCouplings FerromagneticCircle.Countermodels.zeroBond ∧
          FerromagneticCircle.ContractiveBondFactors FerromagneticCircle.Countermodels.zeroBond)
        (FerromagneticCircle.mixedSpinFactor FerromagneticCircle.Countermodels.zeroBond (0, 1) < 1)
  | .couplingSignNotThermalWeightBound =>
      PaperFidelity.Separates
        (FerromagneticCircle.FerromagneticCouplings FerromagneticCircle.Countermodels.negativeTemperature ∧
          FerromagneticCircle.Countermodels.negativeTemperature.thermalEnergy < 0 ∧
          1 < FerromagneticCircle.mixedSpinFactor FerromagneticCircle.Countermodels.negativeTemperature (0, 1))
        (FerromagneticCircle.ContractiveBondFactors FerromagneticCircle.Countermodels.negativeTemperature)
  | .netAttractionNotEveryPairAttractive =>
      PaperFidelity.Separates
        (FerromagneticCircle.Countermodels.mixedChain.PhysicalDomain ∧
          (∑ bond ∈ FerromagneticCircle.Countermodels.mixedChain.bonds,
            FerromagneticCircle.gasPairEnergy FerromagneticCircle.Countermodels.mixedChain bond) = -2 ∧
          FerromagneticCircle.Countermodels.mixedChain.gasInteractionEnergy ![false, true, true] = 2)
        (FerromagneticCircle.FerromagneticCouplings FerromagneticCircle.Countermodels.mixedChain)
  | .normalizedSpinPolynomialNotUnscaledGasPolynomial =>
      PaperFidelity.Separates
        (SpinGasPartition.Countermodels.bondModel.PhysicalDomain ∧
          SpinGasPartition.normalizedPolynomial SpinGasPartition.Countermodels.bondModel 1 = 3 ∧
          SpinGasPartition.rawFugacityPolynomial SpinGasPartition.Countermodels.bondModel 1 = 7)
        (SpinGasPartition.normalizedPolynomial SpinGasPartition.Countermodels.bondModel 1 =
          SpinGasPartition.rawFugacityPolynomial SpinGasPartition.Countermodels.bondModel 1)
  | .labelledIntegralNotSectorCoefficient =>
      PaperFidelity.Separates
        (SpinGasPartition.Countermodels.bondModel.PhysicalDomain ∧
          SpinGasPartition.labelledConfigurationalIntegral SpinGasPartition.Countermodels.bondModel 2 = 8 ∧
          SpinGasPartition.sectorCoefficient
            (SpinGasPartition.pairWeight SpinGasPartition.Countermodels.bondModel) 2 = 4)
        (SpinGasPartition.labelledConfigurationalIntegral SpinGasPartition.Countermodels.bondModel 2 =
          SpinGasPartition.sectorCoefficient
            (SpinGasPartition.pairWeight SpinGasPartition.Countermodels.bondModel) 2)
  | .microscopicDictionaryNotEqualPartitionFunctions =>
      PaperFidelity.Separates
        (SpinGasDictionary.Countermodels.pair.PhysicalDomain ∧
          SpinGasDictionary.Countermodels.pair.FiniteDictionary)
        (SpinGasDictionary.Countermodels.pair.gasPartition =
          SpinGasDictionary.Countermodels.pair.spinPartition)
  | .spinValueNotOccupationWithoutComplement =>
      PaperFidelity.Separates
        (∀ site : Fin 2,
          SpinGasDictionary.occupation (SpinGasDictionary.spinToGas (fun _ => true)) site = 0)
        (SpinGasDictionary.FiniteModel.spinSum (fun _ : Fin 2 => true) =
          (Fintype.card (Fin 2) : ℝ) -
            2 * SpinGasDictionary.FiniteModel.particleNumber (fun _ : Fin 2 => true))
  | .arbitraryLatticeNotUniformFugacity =>
      PaperFidelity.Separates
        (SpinGasDictionary.Countermodels.openChain.PhysicalDomain ∧
          SpinGasDictionary.Countermodels.openChain.FiniteDictionary)
        (∀ site, SpinGasDictionary.Countermodels.openChain.localFugacity site =
          SpinGasDictionary.Countermodels.openChain.localFugacity 0)
  | .zeroFieldNotUnitGasFugacity =>
      PaperFidelity.Separates
        (ActivityCoordinates.Countermodels.ferromagnet.PhysicalDomain ∧
          ActivityCoordinates.Countermodels.ferromagnet.normalizedActivity 0 = 1 ∧
          0 < ActivityCoordinates.Countermodels.ferromagnet.gasFugacity 0)
        (ActivityCoordinates.Countermodels.ferromagnet.gasFugacity 0 = 1)
  | .normalizedCircleNotUnitFugacityCircle =>
      PaperFidelity.Separates
        (Complex.normSq (-1 : ℂ) = 1 ∧
          Complex.normSq (ActivityCoordinates.Countermodels.ferromagnet.toFugacity (-1)) =
            ActivityCoordinates.Countermodels.ferromagnet.fugacityScale ^ 2)
        (Complex.normSq (ActivityCoordinates.Countermodels.ferromagnet.toFugacity (-1)) = 1)
  | .positiveCoefficientDataNotPrintedFinitePartitionEquations =>
      PaperFidelity.Separates
        (FinitePositiveCoefficientDataAvailable wrongFinitePartitionReadout)
        (PrintedEquationsFourAndEight wrongFinitePartitionReadout)
  | .positiveCoefficientDataNotGrandPartitionPolynomialValue =>
      PaperFidelity.Separates
        (FinitePositiveCoefficientDataAvailable wrongFinitePartitionReadout)
        (wrongFinitePartitionReadout.claimedGrandPartitionValue =
          wrongFinitePartitionReadout.constantCoefficient +
            wrongFinitePartitionReadout.linearCoefficient *
              wrongFinitePartitionReadout.activity)
  | .positiveActivityLabelNotPositiveActivityValue =>
      PaperFidelity.Separates
        (PositiveFinitePolynomialCoefficients
            positivelyLabeledNegativeActivityReadout ∧
          SelectedActivityIsLabeledPositive
            positivelyLabeledNegativeActivityReadout ∧
          FinitePolynomialVanishesAtSelectedActivity
            positivelyLabeledNegativeActivityReadout)
        (PositiveActivityMatchesValue
          positivelyLabeledNegativeActivityReadout)
  | .selectedCircleRootNotAllPolynomialRootsOnCircle =>
      PaperFidelity.Separates
        (ReducedCirclePartitionPolynomial.HasPositiveCoefficientsAndSelectedUnitRoot
          positiveCoefficientPolynomialWithOffCircleRoot)
        (ReducedCirclePartitionPolynomial.EveryPartitionRootOnUnitCircle
          positiveCoefficientPolynomialWithOffCircleRoot)
  | .vacuousCircleClaimNotActualFinitePartitionRoot =>
      PaperFidelity.Separates
        (ReducedCirclePartitionPolynomial.EveryPartitionRootOnUnitCircle
          constantFinitePartitionPolynomialWithoutRoots)
        (ReducedCirclePartitionPolynomial.HasFinitePartitionRoot
          constantFinitePartitionPolynomialWithoutRoots)
  | .circleLocationNotAccumulationAtPhysicalPoint =>
      PaperFidelity.Separates
        (∀ zero ∈ finiteCircleZeros, OnUnitCircle zero)
        (∃ zero ∈ finiteCircleZeros,
          ¬SeparatedFromPositivePhysicalPoint zero)
  | .circleLocationNotPositiveRealZero =>
      PaperFidelity.Separates
        (∀ zero ∈ finiteCircleZeros, OnUnitCircle zero)
        (upperCircleZero.realPart = 1)
  | .possibleTransitionLocalizationNotActualTransition =>
      PaperFidelity.Separates
        (PossibleTransitionIsLocalized localizedPointWithoutTransition)
        (PhysicalTransitionExists localizedPointWithoutTransition)
  | .equivalentDescriptionsNotFirstDescriptionTransition =>
      PaperFidelity.Separates
        (EquivalentDescriptionsAgree equivalentDescriptionsWithoutTransition)
        (FirstDescriptionHasTransition equivalentDescriptionsWithoutTransition)
  | .equivalentDescriptionsNotSecondDescriptionTransition =>
      PaperFidelity.Separates
        (EquivalentDescriptionsAgree equivalentDescriptionsWithoutTransition)
        (SecondDescriptionHasTransition equivalentDescriptionsWithoutTransition)
  | .finiteRegularityNotRegularThermodynamicLimit =>
      PaperFidelity.Separates
        (EveryFiniteDescriptionIsRegular finiteRegularityWithLimitingJump)
        (¬LimitingDensityIsSingular finiteRegularityWithLimitingJump)
  | .zeroAccumulationNotPhysicalTransition =>
      PaperFidelity.Separates
        (ZerosAccumulateAtPhysicalPoint accumulationWithoutDensityJump)
        (AccumulationSuppliesPhysicalTransition accumulationWithoutDensityJump)
  | .zeroFactorCircleNotStrictGap =>
      PaperFidelity.Separates
        (OneDimensionalRoots.OnUnitCircle (OneDimensionalRoots.upperEndpoint 0))
        (0 < Complex.normSq (OneDimensionalRoots.upperEndpoint 0 - 1))
  | .nonferromagneticRootNotFerromagneticGap =>
      PaperFidelity.Separates
        (OneDimensionalRoots.FiniteRootFormula 2 1 (-1) ∧
          OneDimensionalRoots.OnUnitCircle (-1))
        (4 * (2 : ℝ) ^ 2 ≤ Complex.normSq ((-1 : ℂ) - 1))
  | .realRootFormulaNotUnitCircle =>
      PaperFidelity.Separates
        (OneDimensionalRoots.FiniteRootFormula (1 / 2) 3 (1 / 8) ∧
          0 < (1 / 8 : ℝ))
        (OneDimensionalRoots.OnUnitCircle (1 / 8))
  | .fixedTemperatureGapNotTemperatureUniformGap =>
      PaperFidelity.Separates
        (∃ parameters : OneDimensionalRoots.ThermalParameters,
          parameters.FiniteTemperatureFerromagnet ∧ parameters.interactionEnergy = 1 ∧
            0 < Complex.normSq (OneDimensionalRoots.upperEndpoint parameters.boltzmannFactor - 1))
        (∃ gap : ℝ, 0 < gap ∧ ∀ parameters : OneDimensionalRoots.ThermalParameters,
          parameters.FiniteTemperatureFerromagnet → parameters.interactionEnergy = 1 →
            gap ≤ Complex.normSq (OneDimensionalRoots.upperEndpoint parameters.boltzmannFactor - 1))

set_option maxRecDepth 250000 in
set_option maxHeartbeats 115000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | uniformCouplingsNotSquareAdjacency =>
      obtain ⟨physical, uniform, notSquare⟩ :=
        SquareLattice.Countermodels.uniform_positive_interactions_do_not_supply_square_adjacency
      exact ⟨⟨physical, uniform⟩, notSquare⟩
  | growingStripNotTwoDimensionalExhaustion =>
      obtain ⟨physical, bonds, notTwoDimensional⟩ :=
        SquareLattice.Countermodels.unbounded_strip_volume_is_not_a_two_dimensional_limit
      exact ⟨⟨physical, bonds⟩, notTwoDimensional⟩
  | squareGeometryNotMatchedThermodynamicReadout =>
      obtain ⟨physical, geometry, unmatched⟩ :=
        SquareLattice.Countermodels.square_geometry_does_not_supply_an_unmatched_thermodynamic_readout
      exact ⟨⟨physical, geometry⟩, unmatched⟩
  | positiveFieldLimitNotOppositeSide =>
      obtain ⟨positive, bounded, notOpposite⟩ :=
        Coexistence.Countermodels.a_positive_field_limit_does_not_supply_the_opposite_side
      exact ⟨⟨positive, bounded⟩, notOpposite⟩
  | oddResponseNotSpontaneousMagnetization =>
      obtain ⟨odd, bounded, response, limits, notSpontaneous⟩ :=
        Coexistence.Countermodels.an_odd_bounded_response_need_not_have_spontaneous_magnetization
      exact ⟨⟨odd, bounded, response, limits⟩, notSpontaneous⟩
  | symmetricEnsembleNotInvariantIndividualState =>
      obtain ⟨physical, zero, aligned, notFixed⟩ :=
        SpinReversal.Countermodels.a_symmetric_finite_ensemble_does_not_fix_each_configuration
      exact ⟨⟨physical, zero, aligned⟩, notFixed⟩
  | positiveActivityNotZeroField =>
      exact Coexistence.Countermodels.positive_activity_does_not_select_zero_field
  | zeroFieldValueNotOneSidedContinuity =>
      obtain ⟨value, limits, notContinuous⟩ := Coexistence.Countermodels.zero_field_value_does_not_remove_a_one_sided_jump
      exact ⟨⟨value, limits⟩, notContinuous⟩
  | densityJumpNotFullMagnetizationJump =>
      obtain ⟨limits, gas, liquid, notDoubled⟩ := Coexistence.Countermodels.density_jump_is_not_the_full_magnetization_jump
      exact ⟨⟨limits, gas, liquid⟩, notDoubled⟩
  | rootDensityNormalizationNotReciprocal =>
      obtain ⟨positive, calibrated, notReciprocal⟩ :=
        Coexistence.Countermodels.reciprocal_root_density_normalization_disagrees_with_equation_thirty_eight
      exact ⟨⟨positive, calibrated⟩, notReciprocal⟩
  | criticalAmplitudeNotDistinctPhaseDensities =>
      obtain ⟨formula, limits, equal, notPositive⟩ := Coexistence.Countermodels.critical_formula_does_not_give_distinct_phase_densities
      exact ⟨⟨formula, limits, equal⟩, notPositive⟩
  | nonnegativeBondNotStrictlyContractive =>
      obtain ⟨physical, signs, factors, notStrict⟩ :=
        FerromagneticCircle.Countermodels.zero_coupling_is_allowed_but_not_a_strict_contraction
      exact ⟨⟨physical, signs, factors⟩, notStrict⟩
  | couplingSignNotThermalWeightBound =>
      obtain ⟨signs, negativeTemperature, largeFactor, notBounded⟩ :=
        FerromagneticCircle.Countermodels.coupling_signs_without_positive_temperature_do_not_bound_the_factors
      exact ⟨⟨signs, negativeTemperature, largeFactor⟩, notBounded⟩
  | netAttractionNotEveryPairAttractive =>
      obtain ⟨physical, totalEnergy, occupiedEnergy, badBond⟩ :=
        FerromagneticCircle.Countermodels.net_attraction_does_not_replace_the_pointwise_pair_sign_condition
      exact ⟨⟨physical, totalEnergy, occupiedEnergy⟩, badBond⟩
  | normalizedSpinPolynomialNotUnscaledGasPolynomial =>
      obtain ⟨normalized, raw⟩ :=
        SpinGasPartition.Countermodels.the_normalized_polynomial_is_not_the_raw_fugacity_polynomial
      exact ⟨⟨SpinGasPartition.Countermodels.bond_model_is_physical, normalized, raw⟩,
        by rw [normalized, raw]; norm_num⟩
  | labelledIntegralNotSectorCoefficient =>
      obtain ⟨labelled, unlabelled⟩ :=
        SpinGasPartition.Countermodels.labelled_configuration_count_is_not_the_unlabelled_sector_weight
      exact ⟨⟨SpinGasPartition.Countermodels.bond_model_is_physical, labelled, unlabelled⟩,
        by rw [labelled, unlabelled]; norm_num⟩
  | microscopicDictionaryNotEqualPartitionFunctions =>
      obtain ⟨physical, dictionary, unequal⟩ :=
        SpinGasDictionary.Countermodels.a_valid_dictionary_does_not_identify_partition_functions
      exact ⟨⟨physical, dictionary⟩, unequal⟩
  | spinValueNotOccupationWithoutComplement =>
      exact SpinGasDictionary.Countermodels.occupation_requires_complementing_the_spin
  | arbitraryLatticeNotUniformFugacity =>
      obtain ⟨physical, dictionary, nonuniform⟩ :=
        SpinGasDictionary.Countermodels.an_irregular_lattice_dictionary_does_not_have_uniform_fugacity
      exact ⟨⟨physical, dictionary⟩, nonuniform⟩
  | zeroFieldNotUnitGasFugacity =>
      obtain ⟨physical, normalized, positive, different⟩ :=
        ActivityCoordinates.Countermodels.zero_field_is_not_unit_gas_fugacity
      exact ⟨⟨physical, normalized, positive⟩, different⟩
  | normalizedCircleNotUnitFugacityCircle =>
      obtain ⟨normalized, rescaled, different⟩ :=
        ActivityCoordinates.Countermodels.a_normalized_circle_root_is_not_a_unit_modulus_fugacity
      exact ⟨⟨normalized, rescaled⟩, different⟩
  | positiveCoefficientDataNotPrintedFinitePartitionEquations =>
      exact
        named_finite_partition_predicates_do_not_supply_equations_four_and_eight
  | positiveCoefficientDataNotGrandPartitionPolynomialValue =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        FinitePositiveCoefficientDataAvailable, wrongFinitePartitionReadout]
  | positiveActivityLabelNotPositiveActivityValue =>
      rcases
        positive_activity_label_without_positive_value_allows_a_partition_zero
        with ⟨positiveCoefficients, positiveLabel, partitionZero,
          notPositiveValue⟩
      exact ⟨⟨positiveCoefficients, positiveLabel, partitionZero⟩,
        notPositiveValue⟩
  | selectedCircleRootNotAllPolynomialRootsOnCircle =>
      exact
        positive_coefficients_and_one_circle_root_do_not_put_all_roots_on_circle
  | vacuousCircleClaimNotActualFinitePartitionRoot =>
      exact universal_circle_statement_without_finite_root_is_vacuous
  | circleLocationNotAccumulationAtPhysicalPoint =>
      rcases circle_location_does_not_imply_accumulation_or_transition with
        ⟨circleLocation, physicalSeparation⟩
      exact ⟨circleLocation, fun ⟨zero, membership, notSeparated⟩ =>
        notSeparated (physicalSeparation zero membership)⟩
  | circleLocationNotPositiveRealZero =>
      refine ⟨circle_location_does_not_imply_accumulation_or_transition.1, ?_⟩
      norm_num [upperCircleZero]
  | possibleTransitionLocalizationNotActualTransition =>
      exact localization_of_possible_transitions_does_not_prove_existence
  | equivalentDescriptionsNotFirstDescriptionTransition =>
      exact ⟨mathematical_equivalence_does_not_create_a_phase_transition.1,
        mathematical_equivalence_does_not_create_a_phase_transition.2.1⟩
  | equivalentDescriptionsNotSecondDescriptionTransition =>
      exact ⟨mathematical_equivalence_does_not_create_a_phase_transition.1,
        mathematical_equivalence_does_not_create_a_phase_transition.2.2⟩
  | finiteRegularityNotRegularThermodynamicLimit =>
      exact ⟨finite_regularity_does_not_exclude_a_limiting_singularity.1,
        fun regularLimit =>
          regularLimit
            finite_regularity_does_not_exclude_a_limiting_singularity.2⟩
  | zeroAccumulationNotPhysicalTransition =>
      exact accumulation_without_physical_bridge_is_not_yet_a_transition
  | zeroFactorCircleNotStrictGap =>
      exact OneDimensionalRoots.Countermodels.zero_factor_retains_circle_but_loses_strict_gap
  | nonferromagneticRootNotFerromagneticGap =>
      obtain ⟨formula, circle, noGap⟩ :=
        OneDimensionalRoots.Countermodels.factor_above_one_retains_a_root_but_not_the_ferromagnetic_gap
      exact ⟨⟨formula, circle⟩, noGap⟩
  | realRootFormulaNotUnitCircle =>
      obtain ⟨formula, positive, noCircle⟩ :=
        OneDimensionalRoots.Countermodels.real_part_formula_without_circle_can_meet_positive_axis
      exact ⟨⟨formula, positive⟩, noCircle⟩
  | fixedTemperatureGapNotTemperatureUniformGap =>
      exact OneDimensionalRoots.inhabited_finite_temperature_gap_is_not_temperature_uniform

theorem fidelity_certificate
    {T : LeeYangTypes}
    (context : SemanticContext T)
    (thermodynamic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicLimit)
    (analyticity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroFreeAnalyticity)
    (transitions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transitionZeros)
    (dictionary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelDictionary)
    (circle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .circleTheorem)
    (localization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .circleLocalization)
    (oneDimensional : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDimensionalModel)
    (twoDimensional : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoDimensionalModel)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | thermodynamicLimit => exact thermodynamic
  | zeroFreeAnalyticity => exact analyticity
  | transitionZeros => exact transitions
  | modelDictionary => exact dictionary
  | circleTheorem => exact circle
  | circleLocalization => exact localization
  | oneDimensionalModel => exact oneDimensional
  | twoDimensionalModel => exact twoDimensional
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.LeeYang1952
