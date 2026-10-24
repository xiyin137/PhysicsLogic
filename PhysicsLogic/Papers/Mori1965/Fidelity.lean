import PhysicsLogic.Papers.Mori1965.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Mori 1965

The complete ledgers retain exact projection geometry, orthogonal
propagation, equation (3.10), the genuine projected memory kernel, plateau
resolution, the controlled short-memory approximation, canonical scalar
products, time-reversal rules, hydrodynamic slow modes, thermal aging,
ordered transport limits, regression hypotheses, and qualified typicality.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Mori1965

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels
open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction

def projectionGeometryResultDependencySteps : List StepId :=
  [.deriveProjectionGeometryResult, .stateProjectionSetup,
    .supplyProjectionGeometryCalculation]

def orthogonalDynamicsResultDependencySteps : List StepId :=
  [.deriveOrthogonalDynamicsResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .supplyOrthogonalDynamicsCalculation]

def projectionResultDependencySteps : List StepId :=
  [.deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation]

def correlationSetupDependencySteps : List StepId :=
  [.stateCorrelationSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation]

def correlationResultDependencySteps : List StepId :=
  [.deriveCorrelationResult, .stateCorrelationSetup, .deriveProjectionResult,
    .stateProjectionSetup, .deriveProjectionGeometryResult,
    .supplyProjectionGeometryCalculation, .deriveOrthogonalDynamicsResult,
    .supplyOrthogonalDynamicsCalculation, .supplyExactEquationCalculation,
    .supplyCorrelationCalculation]

def exactMemoryFormulaDependencySteps : List StepId :=
  [.retainExactMemoryFormulaPackage, .deriveCorrelationResult,
    .stateCorrelationSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation]

def plateauSetupDependencySteps : List StepId :=
  [.statePlateauSetup, .deriveCorrelationResult, .stateCorrelationSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation]

def ordinaryCorrelationResultDependencySteps : List StepId :=
  [.deriveOrdinaryCorrelationResult, .statePlateauSetup,
    .deriveCorrelationResult, .stateCorrelationSetup, .deriveProjectionResult,
    .stateProjectionSetup, .deriveProjectionGeometryResult,
    .supplyProjectionGeometryCalculation, .deriveOrthogonalDynamicsResult,
    .supplyOrthogonalDynamicsCalculation, .supplyExactEquationCalculation,
    .supplyCorrelationCalculation, .supplyOrdinaryCorrelationCalculation]

def plateauResultDependencySteps : List StepId :=
  [.derivePlateauResult, .statePlateauSetup, .deriveCorrelationResult,
    .stateCorrelationSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation,
    .deriveOrdinaryCorrelationResult, .supplyOrdinaryCorrelationCalculation,
    .supplyProjectedPlateauCalculation]

def localSetupDependencySteps : List StepId :=
  [.stateLocalSetup, .deriveCorrelationResult, .stateCorrelationSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation]

def localResultDependencySteps : List StepId :=
  [.deriveLocalResult, .stateLocalSetup, .deriveCorrelationResult,
    .stateCorrelationSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation,
    .supplyLocalCalculation]

def scalarProductSetupDependencySteps : List StepId :=
  [.stateScalarProductSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation]

def scalarProductResultDependencySteps : List StepId :=
  [.deriveScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyScalarProductCalculation]

def canonicalScalarProductResultDependencySteps : List StepId :=
  [.deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation]

def timeReversalSetupDependencySteps : List StepId :=
  [.stateTimeReversalSetup, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation]

def timeReversalResultDependencySteps : List StepId :=
  [.deriveTimeReversalResult, .stateTimeReversalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyTimeReversalCalculation]

def goodVariableSetupDependencySteps : List StepId :=
  [.stateGoodVariableSetup, .deriveLocalResult, .stateLocalSetup,
    .deriveCorrelationResult, .stateCorrelationSetup, .deriveProjectionResult,
    .stateProjectionSetup, .deriveProjectionGeometryResult,
    .supplyProjectionGeometryCalculation, .deriveOrthogonalDynamicsResult,
    .supplyOrthogonalDynamicsCalculation, .supplyExactEquationCalculation,
    .supplyCorrelationCalculation, .supplyLocalCalculation]

def goodVariableResultDependencySteps : List StepId :=
  [.deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .deriveCorrelationResult, .stateCorrelationSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation,
    .supplyLocalCalculation, .supplyGoodVariableCalculation]

def hydrodynamicSetupDependencySteps : List StepId :=
  [.stateHydrodynamicSetup, .deriveGoodVariableResult, .stateGoodVariableSetup,
    .deriveLocalResult, .stateLocalSetup, .deriveCorrelationResult,
    .stateCorrelationSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation,
    .supplyLocalCalculation, .supplyGoodVariableCalculation]

def hydrodynamicReductionDependencySteps : List StepId :=
  [.deriveHydrodynamicReduction, .stateHydrodynamicSetup,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .deriveCorrelationResult, .stateCorrelationSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation,
    .supplyLocalCalculation, .supplyGoodVariableCalculation]

def examplesSetupDependencySteps : List StepId :=
  [.stateExamplesSetup, .deriveGoodVariableResult, .stateGoodVariableSetup,
    .deriveLocalResult, .stateLocalSetup, .deriveCorrelationResult,
    .stateCorrelationSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .supplyCorrelationCalculation,
    .supplyLocalCalculation, .supplyGoodVariableCalculation,
    .deriveTimeReversalResult, .stateTimeReversalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveScalarProductResult, .supplyScalarProductCalculation,
    .supplyPathInterpretation, .supplyTimeReversalCalculation]

def examplesResultDependencySteps : List StepId :=
  [.deriveExamplesResult, .stateExamplesSetup, .deriveGoodVariableResult,
    .stateGoodVariableSetup, .deriveLocalResult, .stateLocalSetup,
    .deriveCorrelationResult, .stateCorrelationSetup, .deriveProjectionResult,
    .stateProjectionSetup, .deriveProjectionGeometryResult,
    .supplyProjectionGeometryCalculation, .deriveOrthogonalDynamicsResult,
    .supplyOrthogonalDynamicsCalculation, .supplyExactEquationCalculation,
    .supplyCorrelationCalculation, .supplyLocalCalculation,
    .supplyGoodVariableCalculation, .deriveTimeReversalResult,
    .stateTimeReversalSetup, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .supplyTimeReversalCalculation, .supplyExamplesCalculation]

def thermalSetupDependencySteps : List StepId :=
  [.stateThermalSetup, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation]

def densityHistoryResultDependencySteps : List StepId :=
  [.deriveDensityHistoryResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .supplyDensityHistoryCalculation]

def conjugateFluxResultDependencySteps : List StepId :=
  [.deriveConjugateFluxResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .supplyConjugateFluxCalculation]

def afterEffectResultDependencySteps : List StepId :=
  [.deriveAfterEffectResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .supplyAfterEffectCalculation]

def thermalResultDependencySteps : List StepId :=
  [.deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation]

def agedSetupDependencySteps : List StepId :=
  [.stateAgedSetup, .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation]

def agedResultDependencySteps : List StepId :=
  [.deriveAgedResult, .stateAgedSetup, .deriveThermalResult,
    .stateThermalSetup, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .supplyAgedCalculation]

def regressionSetupDependencySteps : List StepId :=
  [.stateRegressionSetup, .deriveAgedResult, .stateAgedSetup,
    .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .supplyAgedCalculation]

def regressionResultDependencySteps : List StepId :=
  [.deriveRegressionResult, .stateRegressionSetup, .deriveAgedResult,
    .stateAgedSetup, .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .supplyAgedCalculation, .supplyRegressionCalculation]

def nonequilibriumSetupDependencySteps : List StepId :=
  [.stateNonequilibriumSetup, .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .supplyLocalCalculation, .supplyGoodVariableCalculation]

def nonequilibriumResultDependencySteps : List StepId :=
  [.deriveNonequilibriumResult, .stateNonequilibriumSetup,
    .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .supplyLocalCalculation, .supplyGoodVariableCalculation,
    .supplyNonequilibriumCalculation]

def responseComparisonSetupDependencySteps : List StepId :=
  [.stateResponseComparisonSetup, .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation]

def responseDifferenceResultDependencySteps : List StepId :=
  [.deriveResponseDifferenceResult, .stateResponseComparisonSetup,
    .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .supplyResponseDifferenceCalculation]

def responseComparisonResultDependencySteps : List StepId :=
  [.deriveResponseComparisonResult, .stateResponseComparisonSetup,
    .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveResponseDifferenceResult, .supplyResponseDifferenceCalculation,
    .stateNormalLimitSetup, .supplyNormalLimitCalculation]

def transportSetupDependencySteps : List StepId :=
  [.stateTransportSetup, .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .supplyLocalCalculation, .supplyGoodVariableCalculation]

def fluxExpressionResultDependencySteps : List StepId :=
  [.deriveFluxExpressionResult, .stateTransportSetup, .deriveThermalResult,
    .stateThermalSetup, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .supplyLocalCalculation, .supplyGoodVariableCalculation,
    .supplyFluxExpressionCalculation]

def coefficientLimitResultDependencySteps : List StepId :=
  [.deriveCoefficientLimitResult, .stateTransportSetup, .deriveThermalResult,
    .stateThermalSetup, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .supplyLocalCalculation, .supplyGoodVariableCalculation,
    .deriveFluxExpressionResult, .supplyFluxExpressionCalculation,
    .supplyCoefficientLimitCalculation]

def transportIdentificationResultDependencySteps : List StepId :=
  [.deriveTransportIdentificationResult, .deriveCoefficientLimitResult,
    .stateTransportSetup, .deriveThermalResult, .stateThermalSetup,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .supplyLocalCalculation, .supplyGoodVariableCalculation,
    .deriveFluxExpressionResult, .supplyFluxExpressionCalculation,
    .supplyCoefficientLimitCalculation,
    .supplyTransportIdentificationCalculation]

def transportResultDependencySteps : List StepId :=
  [.deriveTransportResult, .stateTransportSetup, .deriveThermalResult,
    .stateThermalSetup, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup, .deriveLocalResult,
    .stateLocalSetup, .supplyLocalCalculation, .supplyGoodVariableCalculation,
    .deriveFluxExpressionResult, .supplyFluxExpressionCalculation,
    .deriveCoefficientLimitResult, .supplyCoefficientLimitCalculation,
    .deriveTransportIdentificationResult,
    .supplyTransportIdentificationCalculation, .supplyDiluteGasCalculation]

def scopeSetupDependencySteps : List StepId :=
  [.stateScopeSetup, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .derivePlateauResult, .statePlateauSetup,
    .deriveOrdinaryCorrelationResult, .supplyOrdinaryCorrelationCalculation,
    .supplyProjectedPlateauCalculation, .deriveLocalResult, .stateLocalSetup,
    .supplyLocalCalculation, .deriveTimeReversalResult,
    .stateTimeReversalSetup, .supplyTimeReversalCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup,
    .supplyGoodVariableCalculation, .deriveHydrodynamicReduction,
    .stateHydrodynamicSetup, .deriveExamplesResult, .stateExamplesSetup,
    .supplyExamplesCalculation, .deriveThermalResult, .stateThermalSetup,
    .deriveDensityHistoryResult, .supplyDensityHistoryCalculation,
    .deriveConjugateFluxResult, .supplyConjugateFluxCalculation,
    .deriveAfterEffectResult, .supplyAfterEffectCalculation,
    .supplyCausalityCalculation, .deriveAgedResult, .stateAgedSetup,
    .supplyAgedCalculation, .deriveRegressionResult, .stateRegressionSetup,
    .supplyRegressionCalculation, .deriveNonequilibriumResult,
    .stateNonequilibriumSetup, .supplyNonequilibriumCalculation,
    .deriveResponseComparisonResult, .stateResponseComparisonSetup,
    .deriveResponseDifferenceResult, .supplyResponseDifferenceCalculation,
    .stateNormalLimitSetup, .supplyNormalLimitCalculation,
    .deriveTransportResult, .stateTransportSetup, .deriveFluxExpressionResult,
    .supplyFluxExpressionCalculation, .deriveCoefficientLimitResult,
    .supplyCoefficientLimitCalculation, .deriveTransportIdentificationResult,
    .supplyTransportIdentificationCalculation, .supplyDiluteGasCalculation]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .stateScopeSetup, .deriveProjectionResult,
    .stateProjectionSetup, .deriveProjectionGeometryResult,
    .supplyProjectionGeometryCalculation, .deriveOrthogonalDynamicsResult,
    .supplyOrthogonalDynamicsCalculation, .supplyExactEquationCalculation,
    .deriveCanonicalScalarProductResult, .stateScalarProductSetup,
    .deriveScalarProductResult, .supplyScalarProductCalculation,
    .supplyPathInterpretation, .deriveCorrelationResult,
    .stateCorrelationSetup, .supplyCorrelationCalculation,
    .derivePlateauResult, .statePlateauSetup, .deriveOrdinaryCorrelationResult,
    .supplyOrdinaryCorrelationCalculation, .supplyProjectedPlateauCalculation,
    .deriveLocalResult, .stateLocalSetup, .supplyLocalCalculation,
    .deriveTimeReversalResult, .stateTimeReversalSetup,
    .supplyTimeReversalCalculation, .deriveGoodVariableResult,
    .stateGoodVariableSetup, .supplyGoodVariableCalculation,
    .deriveHydrodynamicReduction, .stateHydrodynamicSetup,
    .deriveExamplesResult, .stateExamplesSetup, .supplyExamplesCalculation,
    .deriveThermalResult, .stateThermalSetup, .deriveDensityHistoryResult,
    .supplyDensityHistoryCalculation, .deriveConjugateFluxResult,
    .supplyConjugateFluxCalculation, .deriveAfterEffectResult,
    .supplyAfterEffectCalculation, .supplyCausalityCalculation,
    .deriveAgedResult, .stateAgedSetup, .supplyAgedCalculation,
    .deriveRegressionResult, .stateRegressionSetup,
    .supplyRegressionCalculation, .deriveNonequilibriumResult,
    .stateNonequilibriumSetup, .supplyNonequilibriumCalculation,
    .deriveResponseComparisonResult, .stateResponseComparisonSetup,
    .deriveResponseDifferenceResult, .supplyResponseDifferenceCalculation,
    .stateNormalLimitSetup, .supplyNormalLimitCalculation,
    .deriveTransportResult, .stateTransportSetup, .deriveFluxExpressionResult,
    .supplyFluxExpressionCalculation, .deriveCoefficientLimitResult,
    .supplyCoefficientLimitCalculation, .deriveTransportIdentificationResult,
    .supplyTransportIdentificationCalculation, .supplyDiluteGasCalculation,
    .supplyScopeAssessment]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveProjectionResult, .stateProjectionSetup,
    .deriveProjectionGeometryResult, .supplyProjectionGeometryCalculation,
    .deriveOrthogonalDynamicsResult, .supplyOrthogonalDynamicsCalculation,
    .supplyExactEquationCalculation, .deriveCanonicalScalarProductResult,
    .stateScalarProductSetup, .deriveScalarProductResult,
    .supplyScalarProductCalculation, .supplyPathInterpretation,
    .deriveCorrelationResult, .stateCorrelationSetup,
    .supplyCorrelationCalculation, .derivePlateauResult, .statePlateauSetup,
    .deriveOrdinaryCorrelationResult, .supplyOrdinaryCorrelationCalculation,
    .supplyProjectedPlateauCalculation, .deriveLocalResult, .stateLocalSetup,
    .supplyLocalCalculation, .deriveTimeReversalResult,
    .stateTimeReversalSetup, .supplyTimeReversalCalculation,
    .deriveGoodVariableResult, .stateGoodVariableSetup,
    .supplyGoodVariableCalculation, .deriveHydrodynamicReduction,
    .stateHydrodynamicSetup, .deriveExamplesResult, .stateExamplesSetup,
    .supplyExamplesCalculation, .deriveThermalResult, .stateThermalSetup,
    .deriveDensityHistoryResult, .supplyDensityHistoryCalculation,
    .deriveConjugateFluxResult, .supplyConjugateFluxCalculation,
    .deriveAfterEffectResult, .supplyAfterEffectCalculation,
    .supplyCausalityCalculation, .deriveAgedResult, .stateAgedSetup,
    .supplyAgedCalculation, .deriveRegressionResult, .stateRegressionSetup,
    .supplyRegressionCalculation, .deriveNonequilibriumResult,
    .stateNonequilibriumSetup, .supplyNonequilibriumCalculation,
    .deriveResponseComparisonResult, .stateResponseComparisonSetup,
    .deriveResponseDifferenceResult, .supplyResponseDifferenceCalculation,
    .stateNormalLimitSetup, .supplyNormalLimitCalculation,
    .deriveTransportResult, .stateTransportSetup, .deriveFluxExpressionResult,
    .supplyFluxExpressionCalculation, .deriveCoefficientLimitResult,
    .supplyCoefficientLimitCalculation, .deriveTransportIdentificationResult,
    .supplyTransportIdentificationCalculation, .supplyDiluteGasCalculation,
    .deriveScopeResult, .stateScopeSetup, .supplyScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .projectionSetup, expectedSteps := [.stateProjectionSetup] },
   { claim := .projectionGeometryCalculation, expectedSteps := [.supplyProjectionGeometryCalculation] },
   { claim := .projectionGeometryResult, expectedSteps := projectionGeometryResultDependencySteps },
   { claim := .orthogonalDynamicsCalculation, expectedSteps := [.supplyOrthogonalDynamicsCalculation] },
   { claim := .orthogonalDynamicsResult, expectedSteps := orthogonalDynamicsResultDependencySteps },
   { claim := .exactEquationCalculation, expectedSteps := [.supplyExactEquationCalculation] },
   { claim := .projectionResult, expectedSteps := projectionResultDependencySteps },
   { claim := .correlationSetup, expectedSteps := correlationSetupDependencySteps },
   { claim := .correlationCalculation, expectedSteps := [.supplyCorrelationCalculation] },
   { claim := .correlationResult, expectedSteps := correlationResultDependencySteps },
   { claim := .exactMemoryFormula, expectedSteps := exactMemoryFormulaDependencySteps },
   { claim := .plateauSetup, expectedSteps := plateauSetupDependencySteps },
   { claim := .ordinaryCorrelationCalculation, expectedSteps := [.supplyOrdinaryCorrelationCalculation] },
   { claim := .ordinaryCorrelationResult, expectedSteps := ordinaryCorrelationResultDependencySteps },
   { claim := .projectedPlateauCalculation, expectedSteps := [.supplyProjectedPlateauCalculation] },
   { claim := .plateauResult, expectedSteps := plateauResultDependencySteps },
   { claim := .localSetup, expectedSteps := localSetupDependencySteps },
   { claim := .localCalculation, expectedSteps := [.supplyLocalCalculation] },
   { claim := .localResult, expectedSteps := localResultDependencySteps },
   { claim := .scalarProductSetup, expectedSteps := scalarProductSetupDependencySteps },
   { claim := .scalarProductCalculation, expectedSteps := [.supplyScalarProductCalculation] },
   { claim := .scalarProductResult, expectedSteps := scalarProductResultDependencySteps },
   { claim := .pathInterpretation, expectedSteps := [.supplyPathInterpretation] },
   { claim := .canonicalScalarProductResult, expectedSteps := canonicalScalarProductResultDependencySteps },
   { claim := .timeReversalSetup, expectedSteps := timeReversalSetupDependencySteps },
   { claim := .timeReversalCalculation, expectedSteps := [.supplyTimeReversalCalculation] },
   { claim := .timeReversalResult, expectedSteps := timeReversalResultDependencySteps },
   { claim := .goodVariableSetup, expectedSteps := goodVariableSetupDependencySteps },
   { claim := .goodVariableCalculation, expectedSteps := [.supplyGoodVariableCalculation] },
   { claim := .goodVariableResult, expectedSteps := goodVariableResultDependencySteps },
   { claim := .hydrodynamicSetup, expectedSteps := hydrodynamicSetupDependencySteps },
   { claim := .hydrodynamicReduction, expectedSteps := hydrodynamicReductionDependencySteps },
   { claim := .examplesSetup, expectedSteps := examplesSetupDependencySteps },
   { claim := .examplesCalculation, expectedSteps := [.supplyExamplesCalculation] },
   { claim := .examplesResult, expectedSteps := examplesResultDependencySteps },
   { claim := .thermalSetup, expectedSteps := thermalSetupDependencySteps },
   { claim := .densityHistoryCalculation, expectedSteps := [.supplyDensityHistoryCalculation] },
   { claim := .densityHistoryResult, expectedSteps := densityHistoryResultDependencySteps },
   { claim := .conjugateFluxCalculation, expectedSteps := [.supplyConjugateFluxCalculation] },
   { claim := .conjugateFluxResult, expectedSteps := conjugateFluxResultDependencySteps },
   { claim := .afterEffectCalculation, expectedSteps := [.supplyAfterEffectCalculation] },
   { claim := .afterEffectResult, expectedSteps := afterEffectResultDependencySteps },
   { claim := .causalityCalculation, expectedSteps := [.supplyCausalityCalculation] },
   { claim := .thermalResult, expectedSteps := thermalResultDependencySteps },
   { claim := .agedSetup, expectedSteps := agedSetupDependencySteps },
   { claim := .agedCalculation, expectedSteps := [.supplyAgedCalculation] },
   { claim := .agedResult, expectedSteps := agedResultDependencySteps },
   { claim := .regressionSetup, expectedSteps := regressionSetupDependencySteps },
   { claim := .regressionCalculation, expectedSteps := [.supplyRegressionCalculation] },
   { claim := .regressionResult, expectedSteps := regressionResultDependencySteps },
   { claim := .nonequilibriumSetup, expectedSteps := nonequilibriumSetupDependencySteps },
   { claim := .nonequilibriumCalculation, expectedSteps := [.supplyNonequilibriumCalculation] },
   { claim := .nonequilibriumResult, expectedSteps := nonequilibriumResultDependencySteps },
   { claim := .responseComparisonSetup, expectedSteps := responseComparisonSetupDependencySteps },
   { claim := .responseDifferenceCalculation, expectedSteps := [.supplyResponseDifferenceCalculation] },
   { claim := .responseDifferenceResult, expectedSteps := responseDifferenceResultDependencySteps },
   { claim := .normalLimitSetup, expectedSteps := [.stateNormalLimitSetup] },
   { claim := .normalLimitCalculation, expectedSteps := [.supplyNormalLimitCalculation] },
   { claim := .responseComparisonResult, expectedSteps := responseComparisonResultDependencySteps },
   { claim := .transportSetup, expectedSteps := transportSetupDependencySteps },
   { claim := .fluxExpressionCalculation, expectedSteps := [.supplyFluxExpressionCalculation] },
   { claim := .fluxExpressionResult, expectedSteps := fluxExpressionResultDependencySteps },
   { claim := .coefficientLimitCalculation, expectedSteps := [.supplyCoefficientLimitCalculation] },
   { claim := .coefficientLimitResult, expectedSteps := coefficientLimitResultDependencySteps },
   { claim := .transportIdentificationCalculation, expectedSteps := [.supplyTransportIdentificationCalculation] },
   { claim := .transportIdentificationResult, expectedSteps := transportIdentificationResultDependencySteps },
   { claim := .diluteGasCalculation, expectedSteps := [.supplyDiluteGasCalculation] },
   { claim := .transportResult, expectedSteps := transportResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := scopeSetupDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.supplyScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .projectionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .projectionGeometryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .projectionGeometryResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .orthogonalDynamicsCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .orthogonalDynamicsResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .exactEquationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .projectionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .correlationSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .correlationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .correlationResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .exactMemoryFormula,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .plateauSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .ordinaryCorrelationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .ordinaryCorrelationResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .projectedPlateauCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .plateauResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .localSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .logicalRule, .physicalPrinciple] },
   { claim := .localCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .localResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .logicalRule, .physicalPrinciple] },
   { claim := .scalarProductSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation] },
   { claim := .scalarProductCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .scalarProductResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .pathInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .canonicalScalarProductResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
                           .paperDerivation] },
   { claim := .timeReversalSetup,
     expectedStatuses := [.physicalPrinciple, .interpretiveInference,
                           .paperDerivation, .logicalRule] },
   { claim := .timeReversalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .timeReversalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule] },
   { claim := .goodVariableSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .logicalRule, .physicalPrinciple] },
   { claim := .goodVariableCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .goodVariableResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .logicalRule, .physicalPrinciple] },
   { claim := .hydrodynamicSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .logicalRule, .physicalPrinciple] },
   { claim := .hydrodynamicReduction,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .logicalRule, .physicalPrinciple] },
   { claim := .examplesSetup,
     expectedStatuses := [.logicalRule, .controlledApproximation,
                           .paperDerivation, .physicalPrinciple,
                           .interpretiveInference] },
   { claim := .examplesCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .examplesResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
                           .controlledApproximation, .physicalPrinciple,
                           .interpretiveInference] },
   { claim := .thermalSetup,
     expectedStatuses := [.physicalPrinciple, .interpretiveInference,
                           .paperDerivation, .logicalRule] },
   { claim := .densityHistoryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .densityHistoryResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule] },
   { claim := .conjugateFluxCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .conjugateFluxResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule] },
   { claim := .afterEffectCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .afterEffectResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule] },
   { claim := .causalityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .thermalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule] },
   { claim := .agedSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .physicalPrinciple, .interpretiveInference,
                           .logicalRule] },
   { claim := .agedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .agedResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple, .interpretiveInference,
                           .logicalRule] },
   { claim := .regressionSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation,
                           .controlledApproximation, .interpretiveInference,
                           .logicalRule] },
   { claim := .regressionCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .regressionResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple,
                           .paperDerivation, .interpretiveInference,
                           .logicalRule] },
   { claim := .nonequilibriumSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .logicalRule,
                           .controlledApproximation] },
   { claim := .nonequilibriumCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .nonequilibriumResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
                           .paperDerivation, .logicalRule,
                           .controlledApproximation] },
   { claim := .responseComparisonSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple,
                           .interpretiveInference] },
   { claim := .responseDifferenceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .responseDifferenceResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple,
                           .interpretiveInference] },
   { claim := .normalLimitSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .normalLimitCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .responseComparisonResult,
     expectedStatuses := [.controlledApproximation, .logicalRule,
                           .paperDerivation, .physicalPrinciple,
                           .interpretiveInference] },
   { claim := .transportSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .logicalRule,
                           .controlledApproximation] },
   { claim := .fluxExpressionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .fluxExpressionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule,
                           .controlledApproximation] },
   { claim := .coefficientLimitCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .coefficientLimitResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule,
                           .controlledApproximation] },
   { claim := .transportIdentificationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .transportIdentificationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule,
                           .controlledApproximation] },
   { claim := .diluteGasCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .transportResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .logicalRule,
                           .controlledApproximation] },
   { claim := .scopeSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .controlledApproximation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeResult,
     expectedStatuses := [.openObligation, .logicalRule, .paperDerivation,
                           .physicalPrinciple, .interpretiveInference,
                           .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple,
                           .interpretiveInference, .controlledApproximation,
                           .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .projectionReduction,
     expectedRoutes := [] },
   { route := .forceCorrelation,
     expectedRoutes := [.projectionReduction] },
   { route := .plateauResolution,
     expectedRoutes := [.forceCorrelation] },
   { route := .shortMemoryApproximation,
     expectedRoutes := [.forceCorrelation] },
   { route := .canonicalScalarProduct,
     expectedRoutes := [.projectionReduction] },
   { route := .timeReversalConsequences,
     expectedRoutes := [.canonicalScalarProduct, .forceCorrelation] },
   { route := .goodCollectiveVariables,
     expectedRoutes := [.shortMemoryApproximation] },
   { route := .hydrodynamicSlowModes,
     expectedRoutes := [.goodCollectiveVariables] },
   { route := .collectiveExamples,
     expectedRoutes := [.goodCollectiveVariables, .timeReversalConsequences] },
   { route := .thermalAfterEffect,
     expectedRoutes := [.canonicalScalarProduct, .forceCorrelation] },
   { route := .agedFluctuationLaw,
     expectedRoutes := [.thermalAfterEffect] },
   { route := .regressionTransport,
     expectedRoutes := [.agedFluctuationLaw] },
   { route := .nonequilibriumTransport,
     expectedRoutes := [.thermalAfterEffect, .goodCollectiveVariables] },
   { route := .mechanicalResponseComparison,
     expectedRoutes := [.thermalAfterEffect] },
   { route := .transportCoefficientChain,
     expectedRoutes := [.thermalAfterEffect, .goodCollectiveVariables] },
   { route := .scopeQualification,
     expectedRoutes := [.projectionReduction, .canonicalScalarProduct,
                         .forceCorrelation, .plateauResolution,
                         .shortMemoryApproximation, .timeReversalConsequences,
                         .goodCollectiveVariables, .hydrodynamicSlowModes,
                         .collectiveExamples, .thermalAfterEffect,
                         .agedFluctuationLaw, .regressionTransport,
                         .nonequilibriumTransport,
                         .mechanicalResponseComparison,
                         .transportCoefficientChain] },
   { route := .completeAssessment,
     expectedRoutes := [.projectionReduction, .canonicalScalarProduct,
                         .forceCorrelation, .plateauResolution,
                         .shortMemoryApproximation, .timeReversalConsequences,
                         .goodCollectiveVariables, .hydrodynamicSlowModes,
                         .collectiveExamples, .thermalAfterEffect,
                         .agedFluctuationLaw, .regressionTransport,
                         .nonequilibriumTransport,
                         .mechanicalResponseComparison,
                         .transportCoefficientChain, .scopeQualification] }]

inductive BoundaryId where
  | namedForceCorrelationNotEquationThreeTen
  | vacuousProjectionCalculationsNotProjectionSetup
  | vacuousProjectionCalculationsNotEstablishedReduction
  | projectedPlateauResolutionNotOrdinaryCorrelationIdentity
  | hydrodynamicReductionNotExactLocalEquationIdentity
  | orderedResponseLimitNotFiniteWavevectorAgreement
  | agedFluctuationLawNotPhenomenologicalTransport
  | projectedFluxOrthogonalityNotBareFluxOrthogonality
  | proposedTypicalityNotEstablishedTypicality
  | finiteProjectionNotOrdinaryForceCorrelation
  | fullEvolutionNotForceOrthogonality
  | exactProjectionNotDecayingMemory
  | duplicateVariablesNotGramInverse
  | inverseNamedMatrixNotProjection
  | rotatingDampingNotZeroFrequencyCoefficient
  | abelCoefficientNotFiniteCutoffConvergence
  | stationaryForceNotAmbientCovariance
  | zeroForceMeanNotVanishingForce
  | orthogonalForceNotIndependentInitialState
  | sameProjectedCovarianceNotSameNoiseLaw
  | equalPositionsNotClosedPrediction
  | phaseMarkovNotPositionMarkov
  | localPositionEquationNotMarkovState
  | markovForceNotDecayingPositionMemory
  | zeroLinearPreparationNotExactFiniteFieldCancellation
  | localPreparationNotCouplingUniformCutoff
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .localPreparationNotCouplingUniformCutoff =>
      let data := CanonicalPreparation.Countermodels.threeStateEnsemble
      let selected := CanonicalPreparation.Countermodels.selectedCoordinate
      let residual := CanonicalPreparation.Countermodels.residualObservable
      PaperFidelity.Separates
        (∀ scale : Real, data.NonvacuousFieldResponseAt (fun state => scale * selected state) residual 0 ∧
          HasDerivAt (fun field => (data.withField (fun state => scale * selected state) field).mean residual) 0 0 ∧
          ∀ tolerance : Real, 0 < tolerance → ∃ radius,
            data.ControlsLinearPreparation (fun state => scale * selected state) residual radius tolerance)
        (∃ radius : Real, 0 < radius ∧ ∀ scale : Real, 0 < scale →
          ∀ field : Real, |field| < radius →
            |(data.withField (fun state => scale * selected state) field).mean residual| ≤ 1 / 14)
  | .zeroLinearPreparationNotExactFiniteFieldCancellation =>
      let data := CanonicalPreparation.Countermodels.threeStateEnsemble
      let selected := CanonicalPreparation.Countermodels.selectedCoordinate
      let residual := CanonicalPreparation.Countermodels.residualObservable
      PaperFidelity.Separates
        (data.NonvacuousFieldResponseAt selected residual 0 ∧ data.mean residual = 0 ∧
          HasDerivAt (fun field => (data.withField selected field).mean residual) 0 0 ∧
          (data.withField selected (Real.log 2)).NonvacuousFiniteCanonicalWeightsAt)
        ((data.withField selected (Real.log 2)).mean residual = 0)
  | .namedForceCorrelationNotEquationThreeTen =>
      PaperFidelity.Separates
        (hasNamedForceCorrelationResult wrongNamedForceCorrelationResult)
        (retainsEquationThreeTenValue wrongNamedForceCorrelationResult)
  | .vacuousProjectionCalculationsNotProjectionSetup =>
      PaperFidelity.Separates
        (ProjectionGeometryCalculationAt missingProjectionRoute ∧
          OrthogonalDynamicsCalculationAt missingProjectionRoute ∧
          ExactProjectedEquationCalculationAt missingProjectionRoute)
        (HasProjectionSetupAt missingProjectionRoute)
  | .vacuousProjectionCalculationsNotEstablishedReduction =>
      PaperFidelity.Separates
        (ProjectionGeometryCalculationAt missingProjectionRoute ∧
          OrthogonalDynamicsCalculationAt missingProjectionRoute ∧
          ExactProjectedEquationCalculationAt missingProjectionRoute)
        (HasEstablishedProjectionReductionAt missingProjectionRoute)
  | .projectedPlateauResolutionNotOrdinaryCorrelationIdentity =>
      PaperFidelity.Separates
        (HasOrdinarySecularTailAt resolvedPlateauKernel ∧
          ExcludesProjectedSecularTailAt resolvedPlateauKernel ∧
          AvoidsPlateauCancellationAt resolvedPlateauKernel)
        (IdentifiesOrdinaryAndProjectedCorrelationsAt resolvedPlateauKernel)
  | .hydrodynamicReductionNotExactLocalEquationIdentity =>
      PaperFidelity.Separates
        (retainedModeWithoutEquationIdentity.HydrodynamicReductionAt
          exactHydrodynamicEquation localHydrodynamicEquation
            hydrodynamicRegime)
        (exactHydrodynamicEquation = localHydrodynamicEquation)
  | .orderedResponseLimitNotFiniteWavevectorAgreement =>
      PaperFidelity.Separates
        (AgreesInOrderedLimitAt orderedAgreementWithFiniteMismatch)
        (AgreesAtFiniteWaveVectorAt orderedAgreementWithFiniteMismatch)
  | .agedFluctuationLawNotPhenomenologicalTransport =>
      PaperFidelity.Separates
        (RetainsFluctuationTermAt exactAgedLawWithoutPhenomenology)
        (HasLicensedPhenomenologicalLawAt exactAgedLawWithoutPhenomenology)
  | .projectedFluxOrthogonalityNotBareFluxOrthogonality =>
      PaperFidelity.Separates
        (ProjectedFluxOrthogonalAt projectedFluxWithBareOverlap)
        (BareFluxOrthogonalAt projectedFluxWithBareOverlap)
  | .proposedTypicalityNotEstablishedTypicality =>
      PaperFidelity.Separates
        (HasEstablishedTypicalityAt establishedTypicalityEvidence)
        (HasEstablishedTypicalityAt proposedTypicalityWithCounterexample)
  | .finiteProjectionNotOrdinaryForceCorrelation =>
      PaperFidelity.Separates FiniteProjection.oscillator.NonvacuousProjectedForce
        (∀ time, FiniteProjection.oscillator.ordinaryCorrelation time 0 =
          FiniteProjection.oscillator.projectedCorrelation time 0)
  | .fullEvolutionNotForceOrthogonality =>
      PaperFidelity.Separates FiniteProjection.oscillator.NonvacuousProjectedForce
        (∀ time, FiniteProjection.oscillator.selectedVariables.transpose *
          FiniteProjection.oscillator.equilibriumMetric *
            FiniteProjection.oscillator.ordinaryForce time = 0)
  | .exactProjectionNotDecayingMemory =>
      PaperFidelity.Separates
        (FiniteProjection.oscillator.NonvacuousProjectedForce ∧
          FiniteProjection.OscillatorExactMemoryEquation)
        (Filter.Tendsto (fun time => FiniteProjection.oscillator.dampingKernel time 0 0)
          Filter.atTop (nhds 0))
  | .duplicateVariablesNotGramInverse =>
      PaperFidelity.Separates
        (FiniteProjection.duplicatedVariables.equilibriumMetric.PosDef ∧
          FiniteProjection.duplicatedVariables.selectedVariables 0 0 = 1 ∧
            FiniteProjection.duplicatedVariables.selectedVariables 0 1 = 1)
        (FiniteProjection.duplicatedVariables.inverseGram *
          FiniteProjection.duplicatedVariables.gram = 1)
  | .inverseNamedMatrixNotProjection =>
      PaperFidelity.Separates FiniteProjection.duplicatedVariables.equilibriumMetric.PosDef
        (FiniteProjection.duplicatedVariables.projection *
          FiniteProjection.duplicatedVariables.projection =
            FiniteProjection.duplicatedVariables.projection)
  | .rotatingDampingNotZeroFrequencyCoefficient =>
      PaperFidelity.Separates
        (RotatingMemory.exponentialDamping 1 (1 / 100) 1 = (1 - Complex.I) / 200 ∧
          RotatingMemory.exponentialDamping 1 (1 / 100) 0 = 1 / 100)
        (RotatingMemory.exponentialDamping 1 (1 / 100) 1 =
          RotatingMemory.exponentialDamping 1 (1 / 100) 0)
  | .abelCoefficientNotFiniteCutoffConvergence =>
      let coefficient := PhysicsLogic.Framework.CausalMemoryLocalization.scalarOperator
      PaperFidelity.Separates
        (RotatingMemory.EquationThreeSeventeenAt (coefficient Complex.I)
          (fun lag => coefficient (RotatingMemory.exponentialKernel 0 1 lag))
          (fun lag => coefficient (RotatingMemory.scalarCarrier 1 lag))
          (coefficient (-Complex.I)) ∧ coefficient (-Complex.I) ≠ 0)
        (PhysicsLogic.Framework.CausalMemoryLocalization.ImproperCoefficientLimit
          (fun lag => coefficient (RotatingMemory.exponentialKernel 0 1 lag))
          (fun lag => coefficient (RotatingMemory.scalarCarrier 1 lag))
          (coefficient (-Complex.I)))
  | .stationaryForceNotAmbientCovariance =>
      let model := ClassicalEnsemble.residualModel FiniteProjection.oscillator
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      PaperFidelity.Separates (model.NonvacuousEnsembleResidual law) model.StationaryPropagation
  | .zeroForceMeanNotVanishingForce =>
      let model := ClassicalEnsemble.residualModel FiniteProjection.oscillator
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      PaperFidelity.Separates
        (model.NonvacuousEnsembleResidual law ∧ (∫ initial, model.process 0 initial 0 ∂law) = 0)
        (∀ᵐ initial ∂law, model.process 0 initial 0 = 0)
  | .orthogonalForceNotIndependentInitialState =>
      let model := ClassicalEnsemble.residualModel FiniteProjection.oscillator
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.FourPhaseControl.law
      PaperFidelity.Separates
        (model.NonvacuousEnsembleResidual law ∧
          (∫ initial, ClassicalEnsemble.selectedValue FiniteProjection.oscillator initial 0 *
            model.process 0 initial 0 ∂law) = 0)
        (IndepFun (fun initial => ClassicalEnsemble.selectedValue FiniteProjection.oscillator initial 0)
          (fun initial => model.process 0 initial 0) law)
  | .sameProjectedCovarianceNotSameNoiseLaw =>
      let model := ClassicalEnsemble.residualModel FiniteProjection.oscillator
      let finiteLaw := PhysicsLogic.Framework.FiniteResidualCovariance.FourPhaseControl.law
      let gaussianLaw := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      PaperFidelity.Separates
        (model.NonvacuousEnsembleResidual finiteLaw ∧ model.NonvacuousEnsembleResidual gaussianLaw)
        (model.jointLaw finiteLaw (fun _ : Fin 1 => 0) = model.jointLaw gaussianLaw (fun _ : Fin 1 => 0))
  | .equalPositionsNotClosedPrediction =>
      PaperFidelity.Separates
        (StateSufficiency.positionProcess 0 ![0, 0] = StateSufficiency.positionProcess 0 ![0, 1] ∧
          StateSufficiency.positionProcess (Real.pi / 2) ![0, 0] ≠
            StateSufficiency.positionProcess (Real.pi / 2) ![0, 1])
        (MeasurableStateClosureOn StateSufficiency.positionProcess (Set.Ici 0))
  | .phaseMarkovNotPositionMarkov =>
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      PaperFidelity.Separates
        (MarkovOn StateSufficiency.phaseState law (Set.Ici 0) ∧
          ∀ time initial, StateSufficiency.positionProcess time initial =
            StateSufficiency.phaseState time initial 0)
        (MarkovOn StateSufficiency.positionProcess law (Set.Ici 0))
  | .localPositionEquationNotMarkovState =>
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      PaperFidelity.Separates
        (∀ time initial, HasDerivAt (fun later => StateSufficiency.positionProcess later initial)
          (StateSufficiency.phaseState time initial 1) time)
        (MarkovOn StateSufficiency.positionProcess law (Set.Ici 0))
  | .markovForceNotDecayingPositionMemory =>
      let model := ClassicalEnsemble.residualModel FiniteProjection.oscillator
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      PaperFidelity.Separates
        (model.NonvacuousEnsembleResidual law ∧
          MarkovOn (fun time initial => model.process time initial 0) law (Set.Ici 0))
        (Filter.Tendsto (fun time => FiniteProjection.oscillator.dampingKernel time 0 0)
          Filter.atTop (nhds 0))

set_option maxRecDepth 1500000 in
set_option maxHeartbeats 1200000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | localPreparationNotCouplingUniformCutoff =>
      exact ⟨CanonicalPreparation.Countermodels.every_rescaled_preparation_has_zero_linear_response_and_local_control,
        CanonicalPreparation.Countermodels.zero_linear_response_does_not_supply_a_coupling_independent_field_cutoff⟩
  | zeroLinearPreparationNotExactFiniteFieldCancellation =>
      have witness := CanonicalPreparation.Countermodels.a_zero_linear_force_response_does_not_make_finite_preparation_exact
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1, witness.2.2.2.1⟩, witness.2.2.2.2⟩
  | namedForceCorrelationNotEquationThreeTen =>
      exact named_force_correlation_result_does_not_supply_equation_three_ten_formula
  | vacuousProjectionCalculationsNotProjectionSetup =>
      have witness :=
        vacuous_projection_calculations_do_not_establish_projection_reduction
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2.1⟩
  | vacuousProjectionCalculationsNotEstablishedReduction =>
      have witness :=
        vacuous_projection_calculations_do_not_establish_projection_reduction
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2.2.2.2.2⟩
  | projectedPlateauResolutionNotOrdinaryCorrelationIdentity =>
      have witness :=
        identifying_ordinary_and_projected_correlations_breaks_plateau_resolution
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2⟩
  | hydrodynamicReductionNotExactLocalEquationIdentity =>
      exact hydrodynamic_reduction_does_not_identify_exact_and_local_equations
  | orderedResponseLimitNotFiniteWavevectorAgreement =>
      exact ordered_limit_agreement_does_not_supply_finite_wavevector_equality
  | agedFluctuationLawNotPhenomenologicalTransport =>
      exact exact_aged_law_does_not_supply_phenomenological_law_without_extra_steps
  | projectedFluxOrthogonalityNotBareFluxOrthogonality =>
      exact bare_flux_does_not_inherit_projected_collision_invariant_orthogonality
  | proposedTypicalityNotEstablishedTypicality =>
      have witness :=
        proposed_most_probable_path_typicality_is_not_established_typicality
      exact ⟨witness.2, witness.1⟩
  | finiteProjectionNotOrdinaryForceCorrelation =>
      exact FiniteProjection.full_evolution_cannot_replace_complement_evolution
  | fullEvolutionNotForceOrthogonality =>
      exact FiniteProjection.full_evolution_does_not_preserve_force_orthogonality
  | exactProjectionNotDecayingMemory =>
      exact FiniteProjection.exact_projection_does_not_imply_decaying_memory
  | duplicateVariablesNotGramInverse =>
      have witness := FiniteProjection.duplicated_variables_have_no_identity_gram_inverse
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | inverseNamedMatrixNotProjection =>
      exact FiniteProjection.an_inverse_named_matrix_does_not_make_a_projection
  | rotatingDampingNotZeroFrequencyCoefficient =>
      have witness := RotatingMemory.the_high_frequency_control_has_a_frequency_shift
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | abelCoefficientNotFiniteCutoffConvergence =>
      exact ⟨RotatingMemory.Countermodels.a_nondecaying_memory_still_has_a_nonzero_abel_coefficient,
        RotatingMemory.Countermodels.the_abel_coefficient_does_not_supply_finite_cutoff_convergence.2⟩
  | stationaryForceNotAmbientCovariance =>
      exact ClassicalEnsemble.stationary_projected_noise_does_not_require_ambient_covariance_preservation
  | zeroForceMeanNotVanishingForce =>
      have witness := ClassicalEnsemble.zero_ensemble_force_mean_does_not_remove_the_actual_fluctuations
      exact ⟨⟨ClassicalEnsemble.the_canonical_oscillator_has_an_actual_nonzero_residual_process,
        witness.1⟩, witness.2⟩
  | orthogonalForceNotIndependentInitialState =>
      exact ClassicalEnsemble.classical_force_orthogonality_does_not_imply_initial_statistical_independence
  | sameProjectedCovarianceNotSameNoiseLaw =>
      have witness := ClassicalEnsemble.the_same_projected_covariance_can_give_different_joint_force_laws
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | equalPositionsNotClosedPrediction =>
      have witness := StateSufficiency.equal_current_positions_do_not_determine_the_later_position
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | phaseMarkovNotPositionMarkov =>
      exact StateSufficiency.restoring_momentum_restores_markov_prediction_but_position_alone_fails
  | localPositionEquationNotMarkovState =>
      exact StateSufficiency.a_local_position_equation_does_not_make_position_a_markov_state
  | markovForceNotDecayingPositionMemory =>
      have witness := StateSufficiency.the_projected_force_is_markov_while_the_position_memory_does_not_decay
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {T : MoriTypes}
    (context : SemanticContext T)
    (projection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .projectionReduction)
    (correlation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .forceCorrelation)
    (plateau : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .plateauResolution)
    (shortMemory : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortMemoryApproximation)
    (scalarProduct : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalScalarProduct)
    (timeReversal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .timeReversalConsequences)
    (collective : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .goodCollectiveVariables)
    (hydrodynamic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamicSlowModes)
    (examples : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveExamples)
    (thermal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalAfterEffect)
    (aged : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .agedFluctuationLaw)
    (regression : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regressionTransport)
    (transport : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonequilibriumTransport)
    (response : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mechanicalResponseComparison)
    (coefficient : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transportCoefficientChain)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualification)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | projectionReduction => exact projection
  | forceCorrelation => exact correlation
  | plateauResolution => exact plateau
  | shortMemoryApproximation => exact shortMemory
  | canonicalScalarProduct => exact scalarProduct
  | timeReversalConsequences => exact timeReversal
  | goodCollectiveVariables => exact collective
  | hydrodynamicSlowModes => exact hydrodynamic
  | collectiveExamples => exact examples
  | thermalAfterEffect => exact thermal
  | agedFluctuationLaw => exact aged
  | regressionTransport => exact regression
  | nonequilibriumTransport => exact transport
  | mechanicalResponseComparison => exact response
  | transportCoefficientChain => exact coefficient
  | scopeQualification => exact scope
  | completeAssessment => exact complete

end Fidelity

namespace SemanticContext

theorem certified_force_correlation_retains_the_covariance_inverse
    {T : MoriTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .forceCorrelation) :
    context.framework.selectedComponents.Nonempty ∧
      context.framework.SelectedCovarianceInverseAt := by
  have formulas : context.interpretAtom .exactMemoryFormulaPackage :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .forceCorrelation .exactMemoryFormula (.atom .exactMemoryFormulaPackage)
      certificate
      (by change ClaimId.exactMemoryFormula ∈ correlationRoute.outputs; decide)
      (by rfl)
  exact formulas.1

end SemanticContext

end PhysicsLogic.Papers.Mori1965
