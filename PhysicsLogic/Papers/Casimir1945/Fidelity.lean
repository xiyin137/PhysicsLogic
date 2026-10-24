import PhysicsLogic.Papers.Casimir1945.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Casimir's 1945 Reciprocity Argument

The independently reviewed ledgers preserve fluctuation statistics, parity
correlations, independently assumed regression, field-reversed reciprocity,
equal/opposite parity consequences, thermomolecular limitations, heat-current
representation ambiguity, and the distinction between selected and universal
electrical four-pole reciprocity.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Casimir1945

open PhysicsLogic.Logic

namespace Fidelity

def equilibriumFluctuationStatisticsDependencySteps : List StepId :=
  [.deriveStatisticsResult, .stateStatisticsSetup,
    .supplyStatisticsCalculation]

def timeReversalParityCorrelationDependencySteps : List StepId :=
  [.deriveCorrelationResult, .stateCorrelationSetup,
    .deriveStatisticsResult, .stateStatisticsSetup,
    .supplyStatisticsCalculation, .supplyParityCalculation,
    .stateCorrelationConditions, .supplyCorrelationCalculation]

def independentRegressionHypothesisDependencySteps : List StepId :=
  [.deriveRegressionResult, .stateRegressionSetup,
    .stateRegressionHypothesis, .stateRegressionAssessment]

def fieldReversedParityReciprocityDependencySteps : List StepId :=
  [.deriveGeneralReciprocity, .deriveCorrelationResult,
    .stateCorrelationSetup, .deriveStatisticsResult,
    .stateStatisticsSetup, .supplyStatisticsCalculation,
    .supplyParityCalculation, .stateCorrelationConditions,
    .supplyCorrelationCalculation, .deriveRegressionResult,
    .stateRegressionSetup, .stateRegressionHypothesis,
    .stateRegressionAssessment, .stateZeroSetup, .stateMagneticSetup,
    .supplyZeroCoefficient, .supplyMagneticCoefficient]

def equalParityReciprocityDependencySteps : List StepId :=
  [.deriveEqualParityReciprocity, .deriveGeneralReciprocity,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .deriveStatisticsResult, .stateStatisticsSetup,
    .supplyStatisticsCalculation, .supplyParityCalculation,
    .stateCorrelationConditions, .supplyCorrelationCalculation,
    .deriveRegressionResult, .stateRegressionSetup,
    .stateRegressionHypothesis, .stateRegressionAssessment,
    .stateZeroSetup, .stateMagneticSetup, .supplyZeroCoefficient,
    .supplyMagneticCoefficient]

def oppositeParityAntisymmetryDependencySteps : List StepId :=
  [.deriveOppositeParityAntisymmetry, .deriveGeneralReciprocity,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .deriveStatisticsResult, .stateStatisticsSetup,
    .supplyStatisticsCalculation, .supplyParityCalculation,
    .stateCorrelationConditions, .supplyCorrelationCalculation,
    .deriveRegressionResult, .stateRegressionSetup,
    .stateRegressionHypothesis, .stateRegressionAssessment,
    .stateZeroSetup, .stateMagneticSetup, .supplyZeroCoefficient,
    .supplyMagneticCoefficient]

def pseudoThermostaticAssessmentDependencySteps : List StepId :=
  [.statePseudoThermostaticAssessment]

def qualifiedThermomolecularPressureDependencySteps : List StepId :=
  [.deriveThermomolecularResult, .stateThermomolecularSetup,
    .supplyThermomolecularCalculation,
    .statePseudoThermostaticAssessment]

def conventionQualifiedHeatCurrentDependencySteps : List StepId :=
  [.deriveHeatCurrentResult, .stateHeatCurrentSetup,
    .stateDivergenceBridge, .supplyHeatAmbiguityCalculation,
    .stateHeatConvention, .supplyHeatConventionCalculation]

def everyElectricalFourPolePremiseDependencySteps : List StepId :=
  [.stateAllFourPoles]

def oneFourPoleInsufficiencyDependencySteps : List StepId :=
  [.stateOneFourPoleInsufficient]

def qualifiedElectricalFourPoleDependencySteps : List StepId :=
  [.deriveElectricalResult, .stateElectricalSetup,
    .supplySelectedFourPoleCalculation, .stateAllFourPoles,
    .stateOneFourPoleInsufficient, .supplyTensorCalculation,
    .stateZeroFieldInvariant, .stateMagneticRelation,
    .supplyMagneticCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .statisticsResult,
     expectedSteps := equilibriumFluctuationStatisticsDependencySteps },
   { claim := .correlationResult,
     expectedSteps := timeReversalParityCorrelationDependencySteps },
   { claim := .regressionResult,
     expectedSteps := independentRegressionHypothesisDependencySteps },
   { claim := .generalReciprocity,
     expectedSteps := fieldReversedParityReciprocityDependencySteps },
   { claim := .equalParityReciprocity,
     expectedSteps := equalParityReciprocityDependencySteps },
   { claim := .oppositeParityAntisymmetry,
     expectedSteps := oppositeParityAntisymmetryDependencySteps },
   { claim := .pseudoThermostaticAssessment,
     expectedSteps := pseudoThermostaticAssessmentDependencySteps },
   { claim := .thermomolecularResult,
     expectedSteps := qualifiedThermomolecularPressureDependencySteps },
   { claim := .heatCurrentResult,
     expectedSteps := conventionQualifiedHeatCurrentDependencySteps },
   { claim := .allFourPoles,
     expectedSteps := everyElectricalFourPolePremiseDependencySteps },
   { claim := .oneFourPoleInsufficient,
     expectedSteps := oneFourPoleInsufficiencyDependencySteps },
   { claim := .electricalResult,
     expectedSteps := qualifiedElectricalFourPoleDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .statisticsResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .correlationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .regressionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .generalReciprocity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .equalParityReciprocity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .oppositeParityAntisymmetry,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .pseudoThermostaticAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .thermomolecularResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .heatCurrentResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .allFourPoles, expectedStatuses := [.paperDerivation] },
   { claim := .oneFourPoleInsufficient,
     expectedStatuses := [.paperDerivation] },
   { claim := .electricalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .fluctuationStatistics, expectedRoutes := [] },
   { route := .correlationParity,
     expectedRoutes := [.fluctuationStatistics] },
   { route := .regressionScope, expectedRoutes := [] },
   { route := .reciprocalTransport,
     expectedRoutes := [.correlationParity, .regressionScope] },
   { route := .thermomolecularPressure, expectedRoutes := [] },
   { route := .heatCurrentRepresentation, expectedRoutes := [] },
   { route := .electricalFourPoles, expectedRoutes := [] }]

inductive BoundaryId where
  | namedReciprocityNotPrintedCoefficientEquations
  | fixedDivergenceNotUniqueHeatCurrent
  | oneReciprocalFourPoleNotEveryFourPole
  | stationaryVirtualEntropyNotThermodynamicReciprocityProof
  | fieldReversedReciprocityNotSameFieldReciprocity
  | oppositeParityReciprocityNotOrdinarySymmetry
  | positiveEntropyCurvatureNotQuadraticEntropy
  | quadraticEntropyNotGaussianProbability
  | gaussianProbabilityNotConjugateVariable
  | conjugateVariableNotFluctuationCovariance
  | fluctuationCovarianceNotConjugateNormalization
  | positiveMicroscopicLagNotLaterObservation
  | postLagObservationNotBeforeRelaxation
  | zeroInstantaneousDerivativeNotLaggedRegression
  | finiteDisplacementNotCoarseRegressionDerivative
  | gaussianFluctuationsNotRegressionWindow
  | regressionWindowNotPositiveEntropyCurvature
  | smallOrificeNotTransportEnergy
  | smallOrificeEnergyNotLargeOrificeEnergy
  | smallOrificeRegimeNotLargeOrificeRegime
  | temperatureGradientNotKnudsenPressure
  | knudsenPressureNotSmallOrificeEnergy
  | virtualEntropyStationarityNotZeroEntropyProduction
  | smallOrificeEnergyNotVirtualEntropyStationarity
  | positiveFieldNotFieldReversal
  | fieldReversalNotCrossResistanceRelation
  | fieldReversedResistanceNotSameFieldSymmetry
  | evenSymmetricResistanceNotOddHallResponse
  | oddHallParityNotNonzeroHallResponse
  | oddHallResponseNotEvenSymmetricResistance
  | oneSelectedFourPoleNotRequiredFamily
  | certifiedFourPoleCoverageNotOddHallResponse
  | zeroFieldSymmetryNotFixedNonzeroFieldSymmetry
  | zeroInitialSlopeNotZeroFiniteChange
  | equalParityZeroSlopeNotMixedParityZeroSlope
  | reversibleEquilibriumNotGlobalRelaxation
  | boundedRegressionErrorNotExactCoefficientReciprocity
  | fieldPairedCorrelationNotSameFieldSymmetry
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedReciprocityNotPrintedCoefficientEquations =>
      PaperFidelity.Separates
        (Countermodels.FiveSelectedReciprocityRelations
          Countermodels.wrongNamedReciprocityReadout)
        (Countermodels.RetainsSelectedEquationEighteenFormulas
          Countermodels.wrongNamedReciprocityReadout)
  | .fixedDivergenceNotUniqueHeatCurrent =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance
            (HeatCurrent.Examples.heat 0) HeatCurrent.Examples.cube ∧
          PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance
            (HeatCurrent.Examples.heat 2) HeatCurrent.Examples.cube ∧
          (∀ point ∈ HeatCurrent.Examples.cube, 0 < HeatCurrent.Examples.temperature point) ∧
          PhysicsLogic.Framework.CoordinateCurrent.divergence (HeatCurrent.Examples.heat 0) =
            PhysicsLogic.Framework.CoordinateCurrent.divergence (HeatCurrent.Examples.heat 2))
        (Set.EqOn (HeatCurrent.Examples.heat 0) (HeatCurrent.Examples.heat 2) HeatCurrent.Examples.cube)
  | .oneReciprocalFourPoleNotEveryFourPole =>
      PaperFidelity.Separates
        (Countermodels.Reciprocal Countermodels.symmetricFourPole)
        (∀ fourPole : Countermodels.ReducedFourPoleReadout,
          Countermodels.Reciprocal fourPole)
  | .stationaryVirtualEntropyNotThermodynamicReciprocityProof =>
      PaperFidelity.Separates
        (Countermodels.PseudoThermostaticEntropyStationary
          Countermodels.stationaryVirtualEntropyWithoutReciprocity)
        (Countermodels.ThermodynamicProofOfReciprocity
          Countermodels.stationaryVirtualEntropyWithoutReciprocity)
  | .fieldReversedReciprocityNotSameFieldReciprocity =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ReciprocalTransport.Countermodels.evenContext.FieldReversedParityReciprocityAt
          (PhysicsLogic.Framework.ReciprocalTransport.Countermodels.evenModel .positive))
        ((PhysicsLogic.Framework.ReciprocalTransport.Countermodels.evenModel .positive).kineticCoefficient
          .first .second .positive =
            (PhysicsLogic.Framework.ReciprocalTransport.Countermodels.evenModel .positive).kineticCoefficient
              .second .first .positive)
  | .oppositeParityReciprocityNotOrdinarySymmetry =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ReciprocalTransport.Countermodels.oppositeParityContext.FieldReversedParityReciprocityAt
          (PhysicsLogic.Framework.ReciprocalTransport.Countermodels.oppositeParityModel .zero))
        ((PhysicsLogic.Framework.ReciprocalTransport.Countermodels.oppositeParityModel .zero).kineticCoefficient
          .first .second .zero =
            (PhysicsLogic.Framework.ReciprocalTransport.Countermodels.oppositeParityModel .zero).kineticCoefficient
              .second .first .zero)
  | .positiveEntropyCurvatureNotQuadraticEntropy =>
      PaperFidelity.Separates
        (Countermodels.HasPositiveEntropyCurvaturesAt
          Countermodels.positiveCurvatureWithoutQuadraticEntropy)
        (Countermodels.HasPrintedQuadraticEntropyDeviationAt
          Countermodels.positiveCurvatureWithoutQuadraticEntropy)
  | .quadraticEntropyNotGaussianProbability =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedQuadraticEntropyDeviationAt
          Countermodels.quadraticEntropyWithoutGaussianProbability)
        (Countermodels.HasPrintedGaussianProbabilityAt
          Countermodels.quadraticEntropyWithoutGaussianProbability)
  | .gaussianProbabilityNotConjugateVariable =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedGaussianProbabilityAt
          Countermodels.gaussianProbabilityWithoutConjugateVariable)
        (Countermodels.HasPrintedFirstConjugateAt
          Countermodels.gaussianProbabilityWithoutConjugateVariable)
  | .conjugateVariableNotFluctuationCovariance =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedFirstConjugateAt
          Countermodels.conjugateVariableWithoutFluctuationCovariance)
        (Countermodels.HasPrintedFirstFluctuationCovarianceAt
          Countermodels.conjugateVariableWithoutFluctuationCovariance)
  | .fluctuationCovarianceNotConjugateNormalization =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedFirstFluctuationCovarianceAt
          Countermodels.fluctuationCovarianceWithoutConjugateNormalization)
        (Countermodels.HasPrintedFirstConjugateCovarianceAt
          Countermodels.fluctuationCovarianceWithoutConjugateNormalization)
  | .positiveMicroscopicLagNotLaterObservation =>
      PaperFidelity.Separates
        (Countermodels.HasPositiveMicroscopicLagAt
          Countermodels.positiveLagWithoutLaterObservationInterval)
        (Countermodels.HasRegressionIntervalAfterMicroscopicLagAt
          Countermodels.positiveLagWithoutLaterObservationInterval)
  | .postLagObservationNotBeforeRelaxation =>
      PaperFidelity.Separates
        (Countermodels.HasRegressionIntervalAfterMicroscopicLagAt
          Countermodels.postLagObservationBeyondMacroscopicRelaxation)
        (Countermodels.HasRegressionIntervalBeforeRelaxationAt
          Countermodels.postLagObservationBeyondMacroscopicRelaxation)
  | .zeroInstantaneousDerivativeNotLaggedRegression =>
      PaperFidelity.Separates
        (GaussianOscillator.dynamics.NonvacuousCorrelationAt () 0 1 ∧
          HasDerivAt (fun time => GaussianOscillator.dynamics.correlation () time 0 0) 0 0 ∧
            0 < 2 * Real.pi)
        (GaussianOscillator.finiteRate (2 * Real.pi) ≠ 0)
  | .finiteDisplacementNotCoarseRegressionDerivative =>
      PaperFidelity.Separates
        (Countermodels.HasNonzeroFiniteTimeAverageDisplacementAt
          Countermodels.finiteTimeDisplacementWithoutCoarseDerivative)
        (Countermodels.HasPrintedCoarseRegressionDerivativeAt
          Countermodels.finiteTimeDisplacementWithoutCoarseDerivative)
  | .gaussianFluctuationsNotRegressionWindow =>
      PaperFidelity.Separates
        (Countermodels.postLagObservationBeyondMacroscopicRelaxation
          |>.RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance)
        (Countermodels.HasRegressionIntervalBeforeRelaxationAt
          Countermodels.postLagObservationBeyondMacroscopicRelaxation)
  | .regressionWindowNotPositiveEntropyCurvature =>
      PaperFidelity.Separates
        (Countermodels.regressionWindowWithoutPositiveEntropyCurvature
          |>.RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression)
        (Countermodels.HasPositiveEntropyCurvaturesAt
          Countermodels.regressionWindowWithoutPositiveEntropyCurvature)
  | .smallOrificeNotTransportEnergy =>
      PaperFidelity.Separates
        (Countermodels.HasSmallOrificeRelativeToMeanFreePathAt
          Countermodels.smallOrificeWithoutPrintedTransportEnergy)
        (Countermodels.HasPrintedSmallOrificeTransportEnergyAt
          Countermodels.smallOrificeWithoutPrintedTransportEnergy)
  | .smallOrificeEnergyNotLargeOrificeEnergy =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedSmallOrificeTransportEnergyAt
          Countermodels.smallOrificeEnergyWithoutLargeOrificeEnergy)
        (Countermodels.HasPrintedLargeOrificeTransportEnergyAt
          Countermodels.smallOrificeEnergyWithoutLargeOrificeEnergy)
  | .smallOrificeRegimeNotLargeOrificeRegime =>
      PaperFidelity.Separates
        (Countermodels.HasSmallOrificeRelativeToMeanFreePathAt
          Countermodels.smallOrificeWithoutDistinctLargeOrifice)
        (Countermodels.HasLargeOrificeRelativeToMeanFreePathAt
          Countermodels.smallOrificeWithoutDistinctLargeOrifice)
  | .temperatureGradientNotKnudsenPressure =>
      PaperFidelity.Separates
        (Countermodels.HasPositiveTemperatureGradientAt
          Countermodels.temperatureGradientWithoutKnudsenPressure)
        (Countermodels.HasPrintedKnudsenPressureLawAt
          Countermodels.temperatureGradientWithoutKnudsenPressure)
  | .knudsenPressureNotSmallOrificeEnergy =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedKnudsenPressureLawAt
          Countermodels.smallOrificeWithoutPrintedTransportEnergy)
        (Countermodels.HasPrintedSmallOrificeTransportEnergyAt
          Countermodels.smallOrificeWithoutPrintedTransportEnergy)
  | .virtualEntropyStationarityNotZeroEntropyProduction =>
      PaperFidelity.Separates
        (Countermodels.HasStationaryVirtualEntropyAt
          ThermomolecularOrificeReadout.physicalSmallAndLargeOrificeKnudsenTransport)
        (Countermodels.HasZeroIrreversibleEntropyProductionAt
          ThermomolecularOrificeReadout.physicalSmallAndLargeOrificeKnudsenTransport)
  | .smallOrificeEnergyNotVirtualEntropyStationarity =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedSmallOrificeTransportEnergyAt
          Countermodels.smallOrificeEnergyWithoutStationaryVirtualEntropy)
        (Countermodels.HasStationaryVirtualEntropyAt
          Countermodels.smallOrificeEnergyWithoutStationaryVirtualEntropy)
  | .positiveFieldNotFieldReversal =>
      PaperFidelity.Separates
        (Countermodels.HasPositiveMagneticFieldAt
          Countermodels.positiveFieldWithoutFieldReversal)
        (Countermodels.HasReversedMagneticFieldAt
          Countermodels.positiveFieldWithoutFieldReversal)
  | .fieldReversalNotCrossResistanceRelation =>
      PaperFidelity.Separates
        (Countermodels.HasReversedMagneticFieldAt
          Countermodels.reversedFieldWithoutCrossResistanceRelation)
        (Countermodels.HasFieldReversedCrossResistanceAt
          Countermodels.reversedFieldWithoutCrossResistanceRelation)
  | .fieldReversedResistanceNotSameFieldSymmetry =>
      PaperFidelity.Separates
        (Countermodels.HasFieldReversedCrossResistanceAt
          FieldReversedResistanceHallReadout.physicalFieldReversedOddHallTensor)
        (Countermodels.HasSameFieldCrossResistanceSymmetryAt
          FieldReversedResistanceHallReadout.physicalFieldReversedOddHallTensor)
  | .evenSymmetricResistanceNotOddHallResponse =>
      PaperFidelity.Separates
        (Countermodels.HasEvenSymmetricResistanceAt
          Countermodels.evenSymmetricResistanceWithoutOddHallResponse)
        (Countermodels.HasOddHallResistanceAt
          Countermodels.evenSymmetricResistanceWithoutOddHallResponse)
  | .oddHallParityNotNonzeroHallResponse =>
      PaperFidelity.Separates
        (Countermodels.HasOddHallResistanceAt
          Countermodels.oddButZeroHallResponse)
        (Countermodels.HasNonzeroHallResistanceAt
          Countermodels.oddButZeroHallResponse)
  | .oddHallResponseNotEvenSymmetricResistance =>
      PaperFidelity.Separates
        (Countermodels.HasOddHallResistanceAt
          Countermodels.oddHallResponseWithoutEvenSymmetricResistance)
        (Countermodels.HasEvenSymmetricResistanceAt
          Countermodels.oddHallResponseWithoutEvenSymmetricResistance)
  | .oneSelectedFourPoleNotRequiredFamily =>
      PaperFidelity.Separates
        (Countermodels.CertifiedFourPolesCoverRequiredFamilyAt
          FieldReversedResistanceHallReadout.physicalFieldReversedOddHallTensor)
        (Countermodels.SelectedFourPolesCoverRequiredFamilyAt
          FieldReversedResistanceHallReadout.physicalFieldReversedOddHallTensor)
  | .certifiedFourPoleCoverageNotOddHallResponse =>
      PaperFidelity.Separates
        (Countermodels.CertifiedFourPolesCoverRequiredFamilyAt
          Countermodels.evenSymmetricResistanceWithoutOddHallResponse)
        (Countermodels.HasOddHallResistanceAt
          Countermodels.evenSymmetricResistanceWithoutOddHallResponse)
  | .zeroFieldSymmetryNotFixedNonzeroFieldSymmetry =>
      PaperFidelity.Separates
        (Countermodels.HasZeroFieldCrossResistanceSymmetryAt
          FieldReversedResistanceHallReadout.physicalFieldReversedOddHallTensor)
        (Countermodels.HasSameFieldCrossResistanceSymmetryAt
          FieldReversedResistanceHallReadout.physicalFieldReversedOddHallTensor)
  | .zeroInitialSlopeNotZeroFiniteChange =>
      PaperFidelity.Separates
        (GaussianOscillator.dynamics.NonvacuousCorrelationAt () 0 1 ∧
          GaussianOscillator.dynamics.ReversibleAt () ∧
          HasDerivAt (fun time => GaussianOscillator.dynamics.correlation () time 0 0) 0 0)
        (GaussianOscillator.finiteRate Real.pi = 0)
  | .equalParityZeroSlopeNotMixedParityZeroSlope =>
      PaperFidelity.Separates
        (GaussianOscillator.dynamics.NonvacuousCorrelationAt () 0 1 ∧
          GaussianOscillator.dynamics.ReversibleAt () ∧
          HasDerivAt (fun time => GaussianOscillator.dynamics.correlation () time 0 0) 0 0)
        (HasDerivAt (fun time => GaussianOscillator.dynamics.correlation () time 0 1) 0 0)
  | .reversibleEquilibriumNotGlobalRelaxation =>
      PaperFidelity.Separates
        (GaussianOscillator.dynamics.NonvacuousCorrelationAt () 0 1 ∧
          GaussianOscillator.dynamics.ReversibleAt ())
        (∃ rate : Real, 0 < rate ∧ ∀ time : Real, 0 ≤ time →
          GaussianOscillator.dynamics.correlation () time 0 0 =
            GaussianOscillator.dynamics.correlation () 0 0 0 * Real.exp (-rate * time))
  | .boundedRegressionErrorNotExactCoefficientReciprocity =>
      PaperFidelity.Separates
        (GaussianOscillator.dynamics.NonvacuousCorrelationAt () 0 1 ∧
          GaussianOscillator.dynamics.ReversibleAt () ∧
          |GaussianOscillator.dynamics.regressionResidual
            (GaussianOscillator.perturbedEstimate (1 / 10)) () 1 1 0 1| ≤ 1 / 10 ∧
          |GaussianOscillator.dynamics.regressionResidual
            (GaussianOscillator.perturbedEstimate (1 / 10)) () 1 1 1 0| ≤ 1 / 10)
        (GaussianOscillator.perturbedEstimate (1 / 10) 0 1 () =
          -GaussianOscillator.perturbedEstimate (1 / 10) 1 0 ())
  | .fieldPairedCorrelationNotSameFieldSymmetry =>
      PaperFidelity.Separates
        (GaussianOscillator.signedParameterDynamics.NonvacuousCorrelationAt 1 0 1 ∧
          GaussianOscillator.signedParameterDynamics.ReversibleAt 1 ∧
          GaussianOscillator.signedParameterDynamics.CorrelationReversalAt 1)
        (GaussianOscillator.signedParameterDynamics.correlation 1 (Real.pi / 2) 0 1 =
          GaussianOscillator.signedParameterDynamics.correlation 1 (Real.pi / 2) 1 0)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 50000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedReciprocityNotPrintedCoefficientEquations =>
      exact
        Countermodels.named_reciprocity_output_does_not_supply_selected_equations_eighteen
  | fixedDivergenceNotUniqueHeatCurrent =>
      exact
        HeatCurrent.Examples.positive_temperature_bulk_balance_does_not_fix_the_current_on_the_same_body
  | oneReciprocalFourPoleNotEveryFourPole =>
      exact
        Countermodels.one_reciprocal_four_pole_does_not_make_every_four_pole_reciprocal
  | stationaryVirtualEntropyNotThermodynamicReciprocityProof =>
      exact
        Countermodels.stationary_virtual_entropy_does_not_supply_thermodynamic_proof
  | fieldReversedReciprocityNotSameFieldReciprocity =>
      exact
        PhysicsLogic.Framework.ReciprocalTransport.Countermodels.field_reversed_reciprocity_does_not_imply_same_field_reciprocity
  | oppositeParityReciprocityNotOrdinarySymmetry =>
      exact
        PhysicsLogic.Framework.ReciprocalTransport.Countermodels.opposite_parity_reciprocity_is_not_ordinary_reciprocity
  | positiveEntropyCurvatureNotQuadraticEntropy =>
      exact Countermodels.positive_entropy_curvature_does_not_fix_the_quadratic_entropy_deviation
  | quadraticEntropyNotGaussianProbability =>
      exact Countermodels.quadratic_entropy_does_not_supply_the_gaussian_equilibrium_probability
  | gaussianProbabilityNotConjugateVariable =>
      exact Countermodels.gaussian_equilibrium_probability_does_not_fix_the_conjugate_variable
  | conjugateVariableNotFluctuationCovariance =>
      exact Countermodels.the_conjugate_variable_does_not_fix_the_fluctuation_covariance
  | fluctuationCovarianceNotConjugateNormalization =>
      exact Countermodels.fluctuation_covariance_does_not_fix_conjugate_covariance_normalization
  | positiveMicroscopicLagNotLaterObservation =>
      exact Countermodels.a_positive_microscopic_lag_does_not_supply_a_later_regression_interval
  | postLagObservationNotBeforeRelaxation =>
      exact Countermodels.a_post_lag_interval_need_not_precede_macroscopic_relaxation
  | zeroInstantaneousDerivativeNotLaggedRegression =>
      obtain ⟨slope, lag, zero⟩ := GaussianOscillator.the_same_zero_initial_slope_can_have_zero_finite_lag_change
      exact ⟨⟨GaussianOscillator.the_reversible_gaussian_oscillator_has_two_nonvacuous_fluctuating_observables,
        slope, lag⟩, fun nonzero => nonzero zero⟩
  | finiteDisplacementNotCoarseRegressionDerivative =>
      exact Countermodels.finite_time_displacement_does_not_fix_the_coarse_regression_derivative
  | gaussianFluctuationsNotRegressionWindow =>
      exact Countermodels.complete_gaussian_fluctuation_data_do_not_supply_the_regression_window
  | regressionWindowNotPositiveEntropyCurvature =>
      exact Countermodels.an_intermediate_regression_window_does_not_supply_positive_entropy_curvature
  | smallOrificeNotTransportEnergy =>
      exact Countermodels.a_small_orifice_does_not_fix_its_molecular_transport_energy
  | smallOrificeEnergyNotLargeOrificeEnergy =>
      exact Countermodels.small_orifice_energy_does_not_fix_large_orifice_energy
  | smallOrificeRegimeNotLargeOrificeRegime =>
      exact Countermodels.the_small_orifice_regime_does_not_supply_the_large_orifice_regime
  | temperatureGradientNotKnudsenPressure =>
      exact Countermodels.a_temperature_gradient_does_not_fix_the_knudsen_pressure_ratio
  | knudsenPressureNotSmallOrificeEnergy =>
      exact Countermodels.the_knudsen_pressure_law_does_not_fix_small_orifice_transport_energy
  | virtualEntropyStationarityNotZeroEntropyProduction =>
      exact Countermodels.stationary_virtual_entropy_does_not_eliminate_irreversible_entropy_production
  | smallOrificeEnergyNotVirtualEntropyStationarity =>
      exact Countermodels.small_orifice_transport_energy_does_not_force_virtual_entropy_cancellation
  | positiveFieldNotFieldReversal =>
      exact Countermodels.a_positive_magnetic_field_does_not_supply_its_reversed_field
  | fieldReversalNotCrossResistanceRelation =>
      exact Countermodels.field_reversal_does_not_fix_the_cross_resistance_coefficient
  | fieldReversedResistanceNotSameFieldSymmetry =>
      exact Countermodels.field_reversed_cross_resistance_does_not_imply_same_field_symmetry
  | evenSymmetricResistanceNotOddHallResponse =>
      exact Countermodels.even_symmetric_resistance_does_not_force_an_odd_hall_response
  | oddHallParityNotNonzeroHallResponse =>
      exact Countermodels.an_odd_hall_parity_does_not_supply_a_nonzero_hall_response
  | oddHallResponseNotEvenSymmetricResistance =>
      exact Countermodels.an_odd_hall_response_does_not_force_even_symmetric_resistance
  | oneSelectedFourPoleNotRequiredFamily =>
      exact Countermodels.one_selected_four_pole_does_not_cover_the_required_four_pole_family
  | certifiedFourPoleCoverageNotOddHallResponse =>
      exact Countermodels.certified_four_pole_coverage_does_not_fix_odd_hall_response
  | zeroFieldSymmetryNotFixedNonzeroFieldSymmetry =>
      exact Countermodels.zero_field_resistance_symmetry_does_not_extend_to_fixed_nonzero_field
  | zeroInitialSlopeNotZeroFiniteChange =>
      obtain ⟨nonvacuous, reversal, slope, _, negative⟩ :=
        GaussianOscillator.zero_initial_slope_is_compatible_with_a_nonzero_finite_lag_change
      exact ⟨⟨nonvacuous, reversal, slope⟩, ne_of_lt negative⟩
  | equalParityZeroSlopeNotMixedParityZeroSlope =>
      refine ⟨⟨GaussianOscillator.the_reversible_gaussian_oscillator_has_two_nonvacuous_fluctuating_observables,
        GaussianOscillator.the_actual_oscillator_has_even_displacement_and_odd_velocity_reversal,
        GaussianOscillator.the_actual_displacement_correlation_has_zero_initial_derivative⟩, ?_⟩
      intro zero
      have same := zero.unique GaussianOscillator.the_actual_mixed_parity_correlation_has_nonzero_initial_derivative
      norm_num at same
  | reversibleEquilibriumNotGlobalRelaxation =>
      obtain ⟨nonvacuous, reversal, noRelaxation⟩ :=
        GaussianOscillator.equilibrium_reversal_does_not_supply_global_exponential_relaxation
      exact ⟨⟨nonvacuous, reversal⟩, fun ⟨rate, _, relaxation⟩ => noRelaxation rate relaxation⟩
  | boundedRegressionErrorNotExactCoefficientReciprocity =>
      obtain ⟨nonvacuous, reversal, forward, backward, noExact⟩ :=
        GaussianOscillator.arbitrarily_small_regression_error_does_not_establish_exact_reciprocity
          (1 / 10) (by norm_num)
      exact ⟨⟨nonvacuous, reversal, forward, backward⟩, noExact⟩
  | fieldPairedCorrelationNotSameFieldSymmetry =>
      obtain ⟨nonvacuous, reversal, correlations, noSameField⟩ :=
        GaussianOscillator.actual_field_paired_reversal_does_not_give_same_field_correlation_symmetry
      exact ⟨⟨nonvacuous, reversal, correlations⟩, noSameField⟩

theorem fidelity_certificate
    {T : CasimirTypes}
    (context : SemanticContext T)
    (statistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationStatistics)
    (correlation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationParity)
    (regression : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regressionScope)
    (reciprocity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reciprocalTransport)
    (thermomolecular : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermomolecularPressure)
    (heatCurrent : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heatCurrentRepresentation)
    (electrical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electricalFourPoles) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | fluctuationStatistics => exact statistics
  | correlationParity => exact correlation
  | regressionScope => exact regression
  | reciprocalTransport => exact reciprocity
  | thermomolecularPressure => exact thermomolecular
  | heatCurrentRepresentation => exact heatCurrent
  | electricalFourPoles => exact electrical

end Fidelity

end PhysicsLogic.Papers.Casimir1945
