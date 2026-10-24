import PhysicsLogic.Papers.Einstein1916.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Einstein 1916

The ledgers preserve the separate coordinate/metric setup, vacuum equation,
trace-adjusted sourced equation, qualified Newtonian limit, and predicted
light deflection. Countermodels reject upgrades from covariance, universal
coupling, coordinate-scoped conservation, named equations, or slow-motion
agreement to stronger gravitational claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1916

open PhysicsLogic.Logic

namespace Fidelity

def vacuumEquationDependencySteps : List StepId :=
  [.deriveVacuumEquation, .deriveGeneralCovariance,
    .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
    .stateCovarianceCalculation, .deriveCurvatureOutputs,
    .deriveMetricMeaning, .stateMetricSetup, .stateMetricCalculation,
    .stateCurvatureInput, .stateCurvatureCalculation,
    .stateCurvatureContraction, .stateVacuumSetup,
    .stateVacuumCoordinates, .stateVacuumSelection]

def sourcedEquationDependencySteps : List StepId :=
  [.deriveSourcedEquation, .deriveVacuumEquation,
    .deriveGeneralCovariance, .stateCoincidenceSetup,
    .stateCoordinateReexpressionScope, .stateCovarianceCalculation,
    .deriveCurvatureOutputs, .deriveMetricMeaning, .stateMetricSetup,
    .stateMetricCalculation, .stateCurvatureInput,
    .stateCurvatureCalculation, .stateCurvatureContraction,
    .stateVacuumSetup, .stateVacuumCoordinates, .stateVacuumSelection,
    .stateSourceSetup, .reuseVacuumCoordinates, .stateSourceCalculation,
    .deriveTraceAdjustedSource, .deriveSourcedEquationFormula]

def newtonianLimitDependencySteps : List StepId :=
  [.deriveNewtonLimit, .deriveGeneralMotion, .deriveLocalMotion,
    .deriveMetricMeaning, .stateMetricSetup, .stateMetricCalculation,
    .stateMotionSetup, .stateLocalMotionCalculation,
    .supplyGeneralGeodesicExtension, .deriveSourcedEquation,
    .deriveVacuumEquation, .deriveGeneralCovariance,
    .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
    .stateCovarianceCalculation, .deriveCurvatureOutputs,
    .stateCurvatureInput, .stateCurvatureCalculation,
    .stateCurvatureContraction, .stateVacuumSetup,
    .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
    .reuseVacuumCoordinates, .stateSourceCalculation,
    .deriveTraceAdjustedSource, .deriveSourcedEquationFormula,
    .stateNewtonSetup, .stateNewtonCalculation]

def lightDeflectionDependencySteps : List StepId :=
  [.deriveLightDeflection, .deriveNewtonLimit, .deriveGeneralMotion,
    .deriveLocalMotion, .deriveMetricMeaning, .stateMetricSetup,
    .stateMetricCalculation, .stateMotionSetup,
    .stateLocalMotionCalculation, .supplyGeneralGeodesicExtension,
    .deriveSourcedEquation, .deriveVacuumEquation,
    .deriveGeneralCovariance, .stateCoincidenceSetup,
    .stateCoordinateReexpressionScope, .stateCovarianceCalculation,
    .deriveCurvatureOutputs, .stateCurvatureInput,
    .stateCurvatureCalculation, .stateCurvatureContraction,
    .stateVacuumSetup, .stateVacuumCoordinates, .stateVacuumSelection,
    .stateSourceSetup, .reuseVacuumCoordinates, .stateSourceCalculation,
    .deriveTraceAdjustedSource, .deriveSourcedEquationFormula,
    .stateNewtonSetup, .stateNewtonCalculation, .stateStaticSetup,
    .stateStaticCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .vacuumEquation,
     expectedSteps := vacuumEquationDependencySteps },
   { claim := .sourcedEquation,
     expectedSteps := sourcedEquationDependencySteps },
   { claim := .newtonLimit,
     expectedSteps := newtonianLimitDependencySteps },
   { claim := .lightDeflection,
     expectedSteps := lightDeflectionDependencySteps },
   { claim := .extendedRelativity,
     expectedSteps :=
       [.deriveExtendedRelativity, .deriveNoPreferredSystems, .stateReferenceSetup,
        .stateMachianAssessment, .deriveAcceleratedGravityEquivalence,
        .stateAcceleratedSetup, .stateAcceleratedAssessment, .stateExtensionCalculation] },
   { claim := .matterBalance,
     expectedSteps :=
       [.deriveCovariantMatterBalance, .deriveSourcedEquation, .deriveVacuumEquation,
        .deriveGeneralCovariance, .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .deriveMetricMeaning,
        .stateMetricSetup, .stateMetricCalculation, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateConservationCalculation] },
   { claim := .electromagneticForceBalance,
     expectedSteps :=
       [.deriveElectromagneticForceBalance, .stateElectromagneticSetup,
        .supplyElectromagneticCalculation, .deriveElectromagneticFormula,
        .deriveElectromagneticDictionary] },
   { claim := .conditionalMatterDetermination,
     expectedSteps :=
       [.deriveConditionalMatterDetermination, .deriveSourcedEquation,
        .deriveVacuumEquation, .deriveGeneralCovariance, .stateCoincidenceSetup,
        .stateCoordinateReexpressionScope, .stateCovarianceCalculation,
        .deriveCurvatureOutputs, .deriveMetricMeaning, .stateMetricSetup,
        .stateMetricCalculation, .stateCurvatureInput, .stateCurvatureCalculation,
        .stateCurvatureContraction, .stateVacuumSetup, .stateVacuumCoordinates,
        .stateVacuumSelection, .stateSourceSetup, .reuseVacuumCoordinates,
        .stateSourceCalculation, .deriveTraceAdjustedSource, .deriveSourcedEquationFormula,
        .stateConservationCalculation] },
   { claim := .newtonEquations,
     expectedSteps :=
       [.deriveNewtonEquations, .deriveGeneralMotion, .deriveLocalMotion,
        .deriveMetricMeaning, .stateMetricSetup, .stateMetricCalculation, .stateMotionSetup,
        .stateLocalMotionCalculation, .supplyGeneralGeodesicExtension,
        .deriveSourcedEquation, .deriveVacuumEquation, .deriveGeneralCovariance,
        .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateNewtonSetup, .stateNewtonCalculation] },
   { claim := .metricMeaning,
     expectedSteps :=
       [.deriveMetricMeaning, .stateMetricSetup, .stateMetricCalculation] },
   { claim := .totalConservation,
     expectedSteps :=
       [.deriveTotalConservation, .deriveSourcedEquation, .deriveVacuumEquation,
        .deriveGeneralCovariance, .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .deriveMetricMeaning,
        .stateMetricSetup, .stateMetricCalculation, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateConservationCalculation,
        .deriveTotalEnergyComplex] },
   { claim := .covariance,
     expectedSteps :=
       [.deriveGeneralCovariance, .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation] },
   { claim := .energyExchange,
     expectedSteps :=
       [.deriveEnergyExchange, .deriveSourcedEquation, .deriveVacuumEquation,
        .deriveGeneralCovariance, .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .deriveMetricMeaning,
        .stateMetricSetup, .stateMetricCalculation, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateConservationCalculation] },
   { claim := .freeChargeBalance,
     expectedSteps :=
       [.deriveFreeChargeBalance, .deriveElectromagneticForceBalance,
        .stateElectromagneticSetup, .supplyElectromagneticCalculation,
        .deriveElectromagneticFormula, .deriveElectromagneticDictionary,
        .stateFreeChargeSetup, .supplyFreeChargeCalculation] },
   { claim := .rodClockPredictions,
     expectedSteps :=
       [.deriveRodClockPredictions, .deriveNewtonLimit, .deriveGeneralMotion,
        .deriveLocalMotion, .deriveMetricMeaning, .stateMetricSetup,
        .stateMetricCalculation, .stateMotionSetup, .stateLocalMotionCalculation,
        .supplyGeneralGeodesicExtension, .deriveSourcedEquation, .deriveVacuumEquation,
        .deriveGeneralCovariance, .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateNewtonSetup, .stateNewtonCalculation,
        .stateStaticSetup, .stateStaticCalculation] },
   { claim := .maxwellPoynting,
     expectedSteps :=
       [.deriveMaxwellPoynting, .stateElectromagneticSetup,
        .supplyElectromagneticCalculation, .deriveElectromagneticFormula,
        .deriveElectromagneticDictionary] },
   { claim := .traceAdjustedSource,
     expectedSteps :=
       [.deriveTraceAdjustedSource, .deriveVacuumEquation, .deriveGeneralCovariance,
        .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .deriveMetricMeaning,
        .stateMetricSetup, .stateMetricCalculation, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation] },
   { claim := .relativityAloneInsufficient,
     expectedSteps :=
       [.retainRelativityInsufficiency] },
   { claim := .electromagneticFormula,
     expectedSteps :=
       [.deriveElectromagneticFormula, .stateElectromagneticSetup,
        .supplyElectromagneticCalculation] },
   { claim := .electromagneticDictionary,
     expectedSteps :=
       [.deriveElectromagneticDictionary, .stateElectromagneticSetup,
        .supplyElectromagneticCalculation, .deriveElectromagneticFormula] },
   { claim := .matterConstraint,
     expectedSteps :=
       [.deriveMatterConstraint, .deriveSourcedEquation, .deriveVacuumEquation,
        .deriveGeneralCovariance, .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .deriveMetricMeaning,
        .stateMetricSetup, .stateMetricCalculation, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateConservationCalculation] },
   { claim := .eulerMotion,
     expectedSteps :=
       [.deriveEulerMotion, .deriveCovariantMatterBalance, .deriveSourcedEquation,
        .deriveVacuumEquation, .deriveGeneralCovariance, .stateCoincidenceSetup,
        .stateCoordinateReexpressionScope, .stateCovarianceCalculation,
        .deriveCurvatureOutputs, .deriveMetricMeaning, .stateMetricSetup,
        .stateMetricCalculation, .stateCurvatureInput, .stateCurvatureCalculation,
        .stateCurvatureContraction, .stateVacuumSetup, .stateVacuumCoordinates,
        .stateVacuumSelection, .stateSourceSetup, .reuseVacuumCoordinates,
        .stateSourceCalculation, .deriveTraceAdjustedSource, .deriveSourcedEquationFormula,
        .stateConservationCalculation, .stateFluidSetup, .supplyHydrodynamicCalculation] },
   { claim := .sourcedEquationFormula,
     expectedSteps :=
       [.deriveSourcedEquationFormula, .deriveVacuumEquation, .deriveGeneralCovariance,
        .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .deriveMetricMeaning,
        .stateMetricSetup, .stateMetricCalculation, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation] },
   { claim := .maxwellEquations,
     expectedSteps :=
       [.deriveMaxwellEquations, .stateElectromagneticSetup,
        .supplyElectromagneticCalculation, .deriveElectromagneticFormula,
        .deriveElectromagneticDictionary] },
   { claim := .redshift,
     expectedSteps :=
       [.deriveRedshift, .deriveNewtonLimit, .deriveGeneralMotion, .deriveLocalMotion,
        .deriveMetricMeaning, .stateMetricSetup, .stateMetricCalculation, .stateMotionSetup,
        .stateLocalMotionCalculation, .supplyGeneralGeodesicExtension,
        .deriveSourcedEquation, .deriveVacuumEquation, .deriveGeneralCovariance,
        .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateNewtonSetup, .stateNewtonCalculation,
        .stateStaticSetup, .stateStaticCalculation] },
   { claim := .sourcedEquationValidation,
     expectedSteps :=
       [.validateSourcedEquationByConservation, .deriveSourcedEquation,
        .deriveVacuumEquation, .deriveGeneralCovariance, .stateCoincidenceSetup,
        .stateCoordinateReexpressionScope, .stateCovarianceCalculation,
        .deriveCurvatureOutputs, .deriveMetricMeaning, .stateMetricSetup,
        .stateMetricCalculation, .stateCurvatureInput, .stateCurvatureCalculation,
        .stateCurvatureContraction, .stateVacuumSetup, .stateVacuumCoordinates,
        .stateVacuumSelection, .stateSourceSetup, .reuseVacuumCoordinates,
        .stateSourceCalculation, .deriveTraceAdjustedSource, .deriveSourcedEquationFormula,
        .retainRelativityInsufficiency, .deriveTotalConservation,
        .stateConservationCalculation, .deriveTotalEnergyComplex] },
   { claim := .coordinateLimitation,
     expectedSteps :=
       [.deriveCoordinateLimitation, .stateRotatingSetup, .stateRotatingCalculation] },
   { claim := .perihelion,
     expectedSteps :=
       [.derivePerihelion, .deriveNewtonLimit, .deriveGeneralMotion, .deriveLocalMotion,
        .deriveMetricMeaning, .stateMetricSetup, .stateMetricCalculation, .stateMotionSetup,
        .stateLocalMotionCalculation, .supplyGeneralGeodesicExtension,
        .deriveSourcedEquation, .deriveVacuumEquation, .deriveGeneralCovariance,
        .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateNewtonSetup, .stateNewtonCalculation,
        .stateStaticSetup, .stateStaticCalculation] },
   { claim := .totalEnergyComplex,
     expectedSteps :=
       [.deriveTotalEnergyComplex, .deriveSourcedEquation, .deriveVacuumEquation,
        .deriveGeneralCovariance, .stateCoincidenceSetup, .stateCoordinateReexpressionScope,
        .stateCovarianceCalculation, .deriveCurvatureOutputs, .deriveMetricMeaning,
        .stateMetricSetup, .stateMetricCalculation, .stateCurvatureInput,
        .stateCurvatureCalculation, .stateCurvatureContraction, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .stateSourceSetup,
        .reuseVacuumCoordinates, .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula, .stateConservationCalculation] },
   { claim := .generalMotion,
     expectedSteps :=
       [.deriveGeneralMotion, .deriveLocalMotion, .deriveMetricMeaning, .stateMetricSetup,
        .stateMetricCalculation, .stateMotionSetup, .stateLocalMotionCalculation,
        .supplyGeneralGeodesicExtension] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .vacuumEquation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .interpretiveInference, .deferredCalculation] },
   { claim := .sourcedEquation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .interpretiveInference, .deferredCalculation] },
   { claim := .newtonLimit,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .authorExpectation, .definition, .interpretiveInference,
         .controlledApproximation] },
   { claim := .lightDeflection,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .authorExpectation, .definition, .interpretiveInference,
         .controlledApproximation] },
   { claim := .extendedRelativity,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .interpretiveInference, .importedResult] },
   { claim := .matterBalance,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .electromagneticForceBalance,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .conditionalMatterDetermination,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .newtonEquations,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .authorExpectation,
        .definition, .interpretiveInference, .controlledApproximation] },
   { claim := .metricMeaning,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .totalConservation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .covariance,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference] },
   { claim := .energyExchange,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .freeChargeBalance,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .rodClockPredictions,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .authorExpectation,
        .definition, .interpretiveInference, .controlledApproximation] },
   { claim := .maxwellPoynting,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .traceAdjustedSource,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .relativityAloneInsufficient,
     expectedStatuses :=
       [.interpretiveInference] },
   { claim := .electromagneticFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .electromagneticDictionary,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .matterConstraint,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .eulerMotion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .sourcedEquationFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .maxwellEquations,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .redshift,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .authorExpectation,
        .definition, .interpretiveInference, .controlledApproximation] },
   { claim := .sourcedEquationValidation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .coordinateLimitation,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .perihelion,
     expectedStatuses :=
       [.importedResult, .paperDerivation, .physicalPrinciple, .deferredCalculation,
        .authorExpectation, .definition, .interpretiveInference, .controlledApproximation] },
   { claim := .totalEnergyComplex,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition, .interpretiveInference,
        .deferredCalculation] },
   { claim := .generalMotion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .authorExpectation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .relativityMotivation, expectedRoutes := [] },
   { route := .covarianceAndMetric, expectedRoutes := [] },
   { route := .geodesicMotion,
     expectedRoutes := [.covarianceAndMetric] },
   { route := .vacuumFieldEquation,
     expectedRoutes := [.covarianceAndMetric] },
   { route := .sourcedFieldEquation,
     expectedRoutes := [.vacuumFieldEquation] },
   { route := .conservationAndMatter,
     expectedRoutes := [.sourcedFieldEquation] },
   { route := .hydrodynamicMaterial,
     expectedRoutes := [.conservationAndMatter] },
   { route := .electromagneticMaterial, expectedRoutes := [] },
   { route := .newtonianLimit,
     expectedRoutes := [.geodesicMotion, .sourcedFieldEquation] },
   { route := .staticFieldPredictions,
     expectedRoutes := [.newtonianLimit] }]

inductive BoundaryId where
  | energyCouplingNotTraceAdjustment
  | namedSourceEquationNotPrintedSourceFormula
  | chartConservationNotCoordinateFreeConservation
  | geodesicLabelNotMetricMotionEquation
  | namedVacuumEquationNotPrintedComponentEquation
  | covarianceNotSelectedFieldEquation
  | locallyInertialGeometryNotGlobalFlatness
  | newtonianAgreementNotRelativisticDeflection
  | newtonianAgreementNotRelativisticPerihelion
  | contractedVacuumNotFullFlatness
  | normalConnectionNotZeroCurvature
  | flatCurvatureNotZeroConnection
  | pointVolumeNotUnimodularChart
  | sourceContractionNotModernRicciSign
  | constructedGeometryNotVacuum
  | lowerIndexSymmetryNotUpperIndexPermutation
  | invertibleEuclideanGeometryNotLorentzianSpacetime
  | zeroCouplingNotLocalConservation
  | differentiatedEquationNotMetricIdentity
  | localBalanceNotConstantVolumeCharge
  | zeroSurfaceReadoutNotGauss
deriving DecidableEq, Repr

open RelativityFramework
open PhysicsLogic.Framework.FiniteMetricGeometry

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .energyCouplingNotTraceAdjustment =>
      PaperFidelity.Separates
        (Countermodels.couplesSelectedEnergy
          Countermodels.firstSourcedEquationCandidate)
        (Countermodels.usesSelectedTrace
          Countermodels.firstSourcedEquationCandidate)
  | .namedSourceEquationNotPrintedSourceFormula =>
      PaperFidelity.Separates
        (Countermodels.hasNamedSourcedFieldEquation
          Countermodels.wrongSourcedEquationFormulaModel)
        (Countermodels.retainsEquationsFiftyTwoThroughFiftyThree
          Countermodels.wrongSourcedEquationFormulaModel)
  | .chartConservationNotCoordinateFreeConservation =>
      PaperFidelity.Separates
        (Countermodels.hasFirstCoordinateConservation
          Countermodels.coordinateScopedTotalComplex)
        (Countermodels.hasSecondCoordinateConservation
          Countermodels.coordinateScopedTotalComplex)
  | .geodesicLabelNotMetricMotionEquation =>
      PaperFidelity.Separates
        (Countermodels.geodesicRelativeTo
          Countermodels.geodesicDataWithoutMetricEquation)
        (Countermodels.satisfiesSelectedMetricEquation
          Countermodels.geodesicDataWithoutMetricEquation)
  | .namedVacuumEquationNotPrintedComponentEquation =>
      PaperFidelity.Separates
        (Countermodels.hasNamedVacuumEquation
          Countermodels.wrongEquationFortySevenModel)
        (Countermodels.retainsEquationFortySeven
          Countermodels.wrongEquationFortySevenModel)
  | .covarianceNotSelectedFieldEquation =>
      PaperFidelity.Separates
        (PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.covariantLaw.LawCovariant .selected)
        (∃ candidate model,
          PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.fixedBackground.governedByFieldEquation
            candidate model)
  | .locallyInertialGeometryNotGlobalFlatness =>
      PaperFidelity.Separates
        (PhysicsLogic.Paradigm.SpacetimeAndBackground.LocalGeometryContext.LocallyInertialEverywhere
          PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.locallyInertialCurvedSpacetime
            .selected)
        (¬PhysicsLogic.Paradigm.SpacetimeAndBackground.LocalGeometryContext.HasGlobalCurvature
          PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.locallyInertialCurvedSpacetime
            .selected)
  | .newtonianAgreementNotRelativisticDeflection =>
      PaperFidelity.Separates
        (Countermodels.hasNewtonianSlowMotionAgreement
          Countermodels.newtonianAgreementWithoutRelativisticPredictions)
        (Countermodels.hasRelativisticLightDeflection
          Countermodels.newtonianAgreementWithoutRelativisticPredictions)
  | .newtonianAgreementNotRelativisticPerihelion =>
      PaperFidelity.Separates
        (Countermodels.hasNewtonianSlowMotionAgreement
          Countermodels.newtonianAgreementWithoutRelativisticPredictions)
        (Countermodels.hasRelativisticPerihelionAdvance
          Countermodels.newtonianAgreementWithoutRelativisticPredictions)
  | .contractedVacuumNotFullFlatness =>
      PaperFidelity.Separates
        ((vacuumTidalJet.toDirectContext 0 0).NonvacuousMetricConnectionCurvatureAt ∧
          vacuumTidalJet.ContractedVacuum)
        vacuumTidalJet.FullCurvatureZero
  | .normalConnectionNotZeroCurvature =>
      PaperFidelity.Separates
        (vacuumTidalJet.Coherent ∧ vacuumTidalJet.ConnectionZero)
        vacuumTidalJet.FullCurvatureZero
  | .flatCurvatureNotZeroConnection =>
      PaperFidelity.Separates
        (sphericalFlatJet.Coherent ∧ sphericalFlatJet.FullCurvatureZero)
        sphericalFlatJet.ConnectionZero
  | .pointVolumeNotUnimodularChart =>
      PaperFidelity.Separates
        (sphericalFlatJet.UnitVolumeAtPoint ∧
          sphericalFlatJet.SourceContractionFormula ∧ sphericalFlatJet.sourceSPart 0 0 ≠ 0)
        sphericalFlatJet.UnimodularThroughSecondOrder
  | .sourceContractionNotModernRicciSign =>
      PaperFidelity.Separates
        (nonvacuumCurvatureJet.Coherent ∧ nonvacuumCurvatureJet.SourceContractionFormula)
        (nonvacuumCurvatureJet.sourceRicci 3 3 = nonvacuumCurvatureJet.modernRicci 3 3)
  | .constructedGeometryNotVacuum =>
      PaperFidelity.Separates
        (nonvacuumCurvatureJet.Coherent ∧ nonvacuumCurvatureJet.SourceContractionFormula)
        nonvacuumCurvatureJet.ContractedVacuum
  | .lowerIndexSymmetryNotUpperIndexPermutation =>
      PaperFidelity.Separates
        (sphericalFlatJet.Coherent ∧ PointwiseGeometry.originalGamma sphericalFlatJet 0 1 1 = 1)
        (PointwiseGeometry.originalGamma sphericalFlatJet 0 1 1 =
          PointwiseGeometry.originalGamma sphericalFlatJet 1 0 1)
  | .invertibleEuclideanGeometryNotLorentzianSpacetime =>
      PaperFidelity.Separates
        (euclideanFlatJet.Coherent ∧ euclideanFlatJet.FullCurvatureZero)
        euclideanFlatJet.LorentzianAtPoint
  | .zeroCouplingNotLocalConservation =>
      let source := CoordinateBalance.Countermodels.zeroCoupling
      PaperFidelity.Separates
        (source.domain.Nonempty ∧
          (∀ point ∈ source.domain, CoordinateBalance.RegularAt source.total point) ∧
          source.DifferentiatedFieldEquation ∧ source.MetricIdentity)
        (CoordinateBalance.LocalBalanceOn source.total source.domain)
  | .differentiatedEquationNotMetricIdentity =>
      let source := CoordinateBalance.Countermodels.missingIdentity
      PaperFidelity.Separates
        (source.domain.Nonempty ∧ source.coupling ≠ 0 ∧
          (∀ point ∈ source.domain, CoordinateBalance.RegularAt source.total point) ∧
          source.DifferentiatedFieldEquation)
        (source.MetricIdentity ∨ CoordinateBalance.LocalBalanceOn source.total source.domain)
  | .localBalanceNotConstantVolumeCharge =>
      let current := CoordinateBalance.Countermodels.fillingCurrent
      let region := CoordinateBalance.Countermodels.unitBox
      PaperFidelity.Separates
        (CoordinateBalance.NonvacuousLocalBalance current Set.univ ∧ region.VolumeDomain)
        (region.charge current 0 = region.charge current 1)
  | .zeroSurfaceReadoutNotGauss =>
      let current := CoordinateBalance.Countermodels.fillingCurrent
      let region := CoordinateBalance.Countermodels.unitBox
      PaperFidelity.Separates
        (CoordinateBalance.NonvacuousLocalBalance current Set.univ ∧ region.inwardFlux current 0 = 0)
        (region.GaussCalculation current 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | energyCouplingNotTraceAdjustment =>
      exact Countermodels.energy_coupling_does_not_supply_trace_adjustment
  | namedSourceEquationNotPrintedSourceFormula =>
      exact
        Countermodels.named_sourced_equation_does_not_supply_equations_fifty_two_through_fifty_three
  | chartConservationNotCoordinateFreeConservation =>
      exact
        Countermodels.coordinate_scoped_total_conservation_is_not_coordinate_free
  | geodesicLabelNotMetricMotionEquation =>
      exact Countermodels.geodesic_label_does_not_supply_metric_equation
  | namedVacuumEquationNotPrintedComponentEquation =>
      exact Countermodels.vacuum_label_does_not_supply_equation_forty_seven
  | covarianceNotSelectedFieldEquation =>
      exact
        Countermodels.general_covariance_does_not_select_the_sourced_field_equation
  | locallyInertialGeometryNotGlobalFlatness =>
      obtain ⟨localGeometry, curved⟩ :=
        Countermodels.local_inertial_structure_does_not_imply_global_flatness
      exact ⟨localGeometry, fun flat => flat curved⟩
  | newtonianAgreementNotRelativisticDeflection =>
      obtain ⟨agreement, notDeflection, _notPerihelion⟩ :=
        Countermodels.newtonian_limit_agreement_does_not_supply_relativistic_predictions
      exact ⟨agreement, notDeflection⟩
  | newtonianAgreementNotRelativisticPerihelion =>
      obtain ⟨agreement, _notDeflection, notPerihelion⟩ :=
        Countermodels.newtonian_limit_agreement_does_not_supply_relativistic_predictions
      exact ⟨agreement, notPerihelion⟩
  | contractedVacuumNotFullFlatness =>
      have witness := PointwiseGeometry.pointwise_vacuum_realizes_original_shared_geometry 0 0
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | normalConnectionNotZeroCurvature =>
      have witness := PointwiseGeometry.normal_coordinates_do_not_erase_tidal_curvature
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | flatCurvatureNotZeroConnection =>
      have witness := PointwiseGeometry.flat_curvilinear_metric_need_not_have_zero_gamma
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | pointVolumeNotUnimodularChart =>
      have witness := PointwiseGeometry.unit_determinant_at_a_point_does_not_remove_S_term
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | sourceContractionNotModernRicciSign =>
      have witness := PointwiseGeometry.computed_original_contraction_is_not_the_modern_sign
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | constructedGeometryNotVacuum =>
      have witness := PointwiseGeometry.computed_geometry_does_not_select_the_vacuum_equation
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | lowerIndexSymmetryNotUpperIndexPermutation =>
      have witness := PointwiseGeometry.computed_christoffel_upper_index_cannot_be_permuted
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | invertibleEuclideanGeometryNotLorentzianSpacetime =>
      have witness := PointwiseGeometry.invertible_euclidean_metric_is_not_a_lorentzian_spacetime
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | zeroCouplingNotLocalConservation =>
      obtain ⟨inhabited, regular, equation, identity, noBalance⟩ :=
        CoordinateBalance.Countermodels.zero_coupling_does_not_determine_current_balance
      exact ⟨⟨inhabited, regular, equation, identity⟩, noBalance⟩
  | differentiatedEquationNotMetricIdentity =>
      obtain ⟨inhabited, coupling, regular, equation, noIdentity, noBalance⟩ :=
        CoordinateBalance.Countermodels.differentiated_equation_does_not_supply_metric_identity_or_balance
      exact ⟨⟨inhabited, coupling, regular, equation⟩, fun claim => claim.elim noIdentity noBalance⟩
  | localBalanceNotConstantVolumeCharge =>
      obtain ⟨localBalance, volumeDomain, noConstant⟩ :=
        CoordinateBalance.Countermodels.local_balance_does_not_make_the_enclosed_charge_constant
      exact ⟨⟨localBalance, volumeDomain⟩, noConstant⟩
  | zeroSurfaceReadoutNotGauss =>
      obtain ⟨localBalance, zeroSurface, noGauss⟩ :=
        CoordinateBalance.Countermodels.zero_surface_readout_does_not_supply_gauss
      exact ⟨⟨localBalance, zeroSurface⟩, noGauss⟩

theorem fidelity_certificate
    {T : RelativityTypes}
    (context : SemanticContext T)
    (motivation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativityMotivation)
    (covariance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .covarianceAndMetric)
    (motion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .geodesicMotion)
    (vacuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumFieldEquation)
    (source : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sourcedFieldEquation)
    (conservation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conservationAndMatter)
    (fluid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamicMaterial)
    (electromagnetism : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electromagneticMaterial)
    (newtonian : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .newtonianLimit)
    (predictions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .staticFieldPredictions) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | relativityMotivation => exact motivation
  | covarianceAndMetric => exact covariance
  | geodesicMotion => exact motion
  | vacuumFieldEquation => exact vacuum
  | sourcedFieldEquation => exact source
  | conservationAndMatter => exact conservation
  | hydrodynamicMaterial => exact fluid
  | electromagneticMaterial => exact electromagnetism
  | newtonianLimit => exact newtonian
  | staticFieldPredictions => exact predictions

end Fidelity

namespace SemanticContext

/-- Recover local balance and its conditional volume-boundary consequence
from the declared source output, without resupplying the calculation. -/
theorem certified_total_conservation_retains_volume_balance
    {T : RelativityTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conservationAndMatter) :
    context.framework.selectedTotalEnergyComplexOrdinaryDivergenceFree
        context.metric context.energy context.fieldCoordinates context.situation ∧
      context.framework.selectedTotalEnergyIntegralBalance
        context.metric context.energy context.fieldCoordinates := by
  exact routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .conservationAndMatter .totalConservation (.atom .coordinateScopedTotalConservation)
    certificate
    (by change ClaimId.totalConservation ∈ conservationAndMatterRoute.outputs; decide)
    (by rfl)

/-- Integrating the source-certified balance in time preserves the same current,
volume and boundary. Time-integrability is an additional analytic input. -/
theorem certified_total_conservation_retains_finite_time_budget
    {T : RelativityTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conservationAndMatter)
    (component : Fin 4) (region : CoordinateBalance.Region) (start finish : ℝ)
    (inputs : ∀ time ∈ Set.uIcc start finish, region.IntegralInput
      (context.framework.selectedTotalEnergyCurrent context.metric context.energy component)
      {point | context.framework.coordinatePointAdmissibleIn point context.fieldCoordinates} time)
    (integrableFlux : IntervalIntegrable
      (region.inwardFlux
        (context.framework.selectedTotalEnergyCurrent context.metric context.energy component))
      MeasureTheory.volume start finish) :
    region.charge (context.framework.selectedTotalEnergyCurrent context.metric context.energy component) finish -
      region.charge (context.framework.selectedTotalEnergyCurrent context.metric context.energy component) start =
        region.netInwardTransport
          (context.framework.selectedTotalEnergyCurrent context.metric context.energy component) start finish := by
  apply region.integral_balance_gives_finite_time_budget _ start finish _ integrableFlux
  intro time inside
  exact (context.certified_total_conservation_retains_volume_balance certificate).2
    component region time (inputs time inside)

/-- A downstream client can recover the actual curvature trace and geometric
vacuum equation directly from the certified route, not from new hypotheses. -/
theorem certified_vacuum_route_retains_original_curvature_formulas
    {T : RelativityTypes}
    (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumFieldEquation) :
    context.framework.EquationFortyThreeRiemannChristoffelFormulaAt context.metric ∧
      context.framework.EquationFortyFourIndexContractionAt context.metric ∧
        context.framework.EquationFortyFourContractedCurvatureFormulaAt context.metric ∧
          context.framework.EquationFortySevenVacuumFormulaBundleAt
            context.metric context.fieldCoordinates := by
  have curvature : context.interpretAtom .curvatureTensorOutputs :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .vacuumFieldEquation .curvatureOutputs (.atom .curvatureTensorOutputs)
      certificate
      (by change ClaimId.curvatureOutputs ∈ vacuumFieldEquationRoute.outputs; decide)
      (by rfl)
  have vacuum : context.interpretAtom .vacuumEquationWithNonflatFields :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .vacuumFieldEquation .vacuumEquation (.atom .vacuumEquationWithNonflatFields)
      certificate
      (by change ClaimId.vacuumEquation ∈ vacuumFieldEquationRoute.outputs; decide)
      (by rfl)
  exact ⟨curvature.2.2.1, curvature.2.2.2.1, curvature.2.2.2, vacuum.2⟩

end SemanticContext

end PhysicsLogic.Papers.Einstein1916
