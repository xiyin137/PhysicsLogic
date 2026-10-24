import PhysicsLogic.Papers.LiebRobinson1972.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for LiebRobinson1972

All original source claims preserve original finite-range quasi-local dynamics, the exterior asymptotic commutator bound, interaction-dependent velocity, selected exponential and slower-tail refinements, quasi-local approximation, invariant-state decomposition, and unresolved sharp-velocity scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LiebRobinson1972

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels

def dynamicsResultDependencySteps : List StepId :=
  [.deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction]

def localSetupDependencySteps : List StepId :=
  [.stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction]

def basisReductionResultDependencySteps : List StepId :=
  [.deriveBasisReductionResult, .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup,
   .supplyDynamicsConstruction, .supplyBasisReductionCalculation]

def differentialInequalityResultDependencySteps : List StepId :=
  [.deriveDifferentialInequalityResult, .stateLocalSetup, .deriveDynamicsResult,
   .stateDynamicsSetup, .supplyDynamicsConstruction, .deriveBasisReductionResult,
   .supplyBasisReductionCalculation, .supplyDifferentialInequalityCalculation]

def greenFunctionResultDependencySteps : List StepId :=
  [.deriveGreenFunctionResult, .deriveDifferentialInequalityResult, .stateLocalSetup,
   .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .supplyDifferentialInequalityCalculation, .supplyGreenFunctionCalculation]

def contourEstimateResultDependencySteps : List StepId :=
  [.deriveContourEstimateResult, .deriveGreenFunctionResult,
   .deriveDifferentialInequalityResult, .stateLocalSetup, .deriveDynamicsResult,
   .stateDynamicsSetup, .supplyDynamicsConstruction, .deriveBasisReductionResult,
   .supplyBasisReductionCalculation, .supplyDifferentialInequalityCalculation,
   .supplyGreenFunctionCalculation, .supplyContourEstimateCalculation]

def localConeBoundDependencySteps : List StepId :=
  [.assembleLocalConeBound, .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup,
   .supplyDynamicsConstruction, .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation]

def finiteInformationVelocityDependencySteps : List StepId :=
  [.deriveFiniteInformationVelocity, .deriveContourEstimateResult, .deriveGreenFunctionResult,
   .deriveDifferentialInequalityResult, .stateLocalSetup, .deriveDynamicsResult,
   .stateDynamicsSetup, .supplyDynamicsConstruction, .deriveBasisReductionResult,
   .supplyBasisReductionCalculation, .supplyDifferentialInequalityCalculation,
   .supplyGreenFunctionCalculation, .supplyContourEstimateCalculation,
   .statePhysicalInterpretationBridge]

def finiteGroupVelocityDependencySteps : List StepId :=
  [.deriveFiniteGroupVelocity, .assembleLocalConeBound, .stateLocalSetup,
   .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope]

def exponentialTailConeResultDependencySteps : List StepId :=
  [.deriveExponentialTailConeResult, .stateExponentialTailSetup,
   .deferExponentialTailRefinement]

def exponentialTailVelocityDependencySteps : List StepId :=
  [.deriveExponentialTailVelocity, .deriveExponentialTailConeResult,
   .stateExponentialTailSetup, .deferExponentialTailRefinement,
   .stateExponentialTailInterpretationBridge]

def exponentialTailResultDependencySteps : List StepId :=
  [.deriveExponentialTailResult, .stateExponentialTailSetup, .deriveExponentialTailConeResult,
   .deferExponentialTailRefinement, .deriveExponentialTailVelocity,
   .stateExponentialTailInterpretationBridge, .recordExponentialTailCalculationScope]

def slowerTailDecreaseResultDependencySteps : List StepId :=
  [.deriveSlowerTailDecreaseResult, .stateSlowerTailSetup, .deferSlowerTailRefinement]

def slowerTailAssessmentDependencySteps : List StepId :=
  [.deriveSlowerTailAssessment, .stateSlowerTailSetup, .deriveSlowerTailDecreaseResult,
   .deferSlowerTailRefinement, .recordSlowerTailCalculationScope]

def velocityUpperBoundAssessmentDependencySteps : List StepId :=
  [.deriveVelocityUpperBoundAssessment, .deriveFiniteGroupVelocity, .assembleLocalConeBound,
   .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope,
   .supplyVelocityUpperBoundCalculation]

def qualifiedVelocityAssessmentDependencySteps : List StepId :=
  [.deriveQualifiedVelocityAssessment, .deriveFiniteGroupVelocity, .assembleLocalConeBound,
   .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope,
   .deriveVelocityUpperBoundAssessment, .supplyVelocityUpperBoundCalculation,
   .recordHierarchyConvergenceOpen]

def quasiLocalSetupDependencySteps : List StepId :=
  [.stateQuasiLocalSetup, .deriveFiniteGroupVelocity, .assembleLocalConeBound,
   .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope]

def quasiLocalResultDependencySteps : List StepId :=
  [.deriveQuasiLocalResult, .stateQuasiLocalSetup, .deriveFiniteGroupVelocity,
   .assembleLocalConeBound, .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup,
   .supplyDynamicsConstruction, .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope,
   .supplyQuasiLocalExtensionCalculation]

def invariantRepresentationSetupDependencySteps : List StepId :=
  [.stateInvariantRepresentationSetup, .deriveQuasiLocalResult, .stateQuasiLocalSetup,
   .deriveFiniteGroupVelocity, .assembleLocalConeBound, .stateLocalSetup,
   .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope,
   .supplyQuasiLocalExtensionCalculation]

def gAbelianResultDependencySteps : List StepId :=
  [.deriveGAbelianResult, .stateInvariantRepresentationSetup, .deriveQuasiLocalResult,
   .stateQuasiLocalSetup, .deriveFiniteGroupVelocity, .assembleLocalConeBound,
   .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope,
   .supplyQuasiLocalExtensionCalculation, .supplyConeMeanCalculation, .supplyGAbelianInference]

def decompositionSetupDependencySteps : List StepId :=
  [.stateDecompositionSetup, .deriveGAbelianResult, .stateInvariantRepresentationSetup,
   .deriveQuasiLocalResult, .stateQuasiLocalSetup, .deriveFiniteGroupVelocity,
   .assembleLocalConeBound, .stateLocalSetup, .deriveDynamicsResult, .stateDynamicsSetup,
   .supplyDynamicsConstruction, .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope,
   .supplyQuasiLocalExtensionCalculation, .supplyConeMeanCalculation, .supplyGAbelianInference]

def decompositionResultDependencySteps : List StepId :=
  [.deriveDecompositionResult, .stateDecompositionSetup, .deriveGAbelianResult,
   .stateInvariantRepresentationSetup, .deriveQuasiLocalResult, .stateQuasiLocalSetup,
   .deriveFiniteGroupVelocity, .assembleLocalConeBound, .stateLocalSetup,
   .deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction,
   .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope,
   .supplyQuasiLocalExtensionCalculation, .supplyConeMeanCalculation,
   .supplyGAbelianInference, .supplyDecompositionTheorem]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveDynamicsResult, .stateDynamicsSetup,
   .supplyDynamicsConstruction, .deriveFiniteGroupVelocity, .assembleLocalConeBound,
   .stateLocalSetup, .deriveBasisReductionResult, .supplyBasisReductionCalculation,
   .deriveDifferentialInequalityResult, .supplyDifferentialInequalityCalculation,
   .deriveGreenFunctionResult, .supplyGreenFunctionCalculation, .deriveContourEstimateResult,
   .supplyContourEstimateCalculation, .deriveFiniteInformationVelocity,
   .statePhysicalInterpretationBridge, .recordExactZeroScope, .deriveExponentialTailResult,
   .stateExponentialTailSetup, .deriveExponentialTailConeResult,
   .deferExponentialTailRefinement, .deriveExponentialTailVelocity,
   .stateExponentialTailInterpretationBridge, .recordExponentialTailCalculationScope,
   .deriveSlowerTailAssessment, .stateSlowerTailSetup, .deriveSlowerTailDecreaseResult,
   .deferSlowerTailRefinement, .recordSlowerTailCalculationScope,
   .deriveQualifiedVelocityAssessment, .deriveVelocityUpperBoundAssessment,
   .supplyVelocityUpperBoundCalculation, .recordHierarchyConvergenceOpen,
   .deriveQuasiLocalResult, .stateQuasiLocalSetup, .supplyQuasiLocalExtensionCalculation,
   .deriveGAbelianResult, .stateInvariantRepresentationSetup, .supplyConeMeanCalculation,
   .supplyGAbelianInference, .deriveDecompositionResult, .stateDecompositionSetup,
   .supplyDecompositionTheorem]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .dynamicsSetup, expectedSteps := [.stateDynamicsSetup] },
   { claim := .dynamicsConstruction, expectedSteps := [.supplyDynamicsConstruction] },
   { claim := .dynamicsResult, expectedSteps := dynamicsResultDependencySteps },
   { claim := .localSetup, expectedSteps := localSetupDependencySteps },
   { claim := .basisReductionCalculation, expectedSteps := [.supplyBasisReductionCalculation] },
   { claim := .basisReductionResult, expectedSteps := basisReductionResultDependencySteps },
   { claim := .differentialInequalityCalculation, expectedSteps := [.supplyDifferentialInequalityCalculation] },
   { claim := .differentialInequalityResult, expectedSteps := differentialInequalityResultDependencySteps },
   { claim := .greenFunctionCalculation, expectedSteps := [.supplyGreenFunctionCalculation] },
   { claim := .greenFunctionResult, expectedSteps := greenFunctionResultDependencySteps },
   { claim := .contourEstimateCalculation, expectedSteps := [.supplyContourEstimateCalculation] },
   { claim := .contourEstimateResult, expectedSteps := contourEstimateResultDependencySteps },
   { claim := .localConeBound, expectedSteps := localConeBoundDependencySteps },
   { claim := .physicalInterpretationBridge, expectedSteps := [.statePhysicalInterpretationBridge] },
   { claim := .finiteInformationVelocity, expectedSteps := finiteInformationVelocityDependencySteps },
   { claim := .exactZeroScope, expectedSteps := [.recordExactZeroScope] },
   { claim := .finiteGroupVelocity, expectedSteps := finiteGroupVelocityDependencySteps },
   { claim := .exponentialTailSetup, expectedSteps := [.stateExponentialTailSetup] },
   { claim := .exponentialTailRefinement, expectedSteps := [.deferExponentialTailRefinement] },
   { claim := .exponentialTailConeResult, expectedSteps := exponentialTailConeResultDependencySteps },
   { claim := .exponentialTailInterpretationBridge, expectedSteps := [.stateExponentialTailInterpretationBridge] },
   { claim := .exponentialTailVelocity, expectedSteps := exponentialTailVelocityDependencySteps },
   { claim := .exponentialTailCalculationScope, expectedSteps := [.recordExponentialTailCalculationScope] },
   { claim := .exponentialTailResult, expectedSteps := exponentialTailResultDependencySteps },
   { claim := .slowerTailSetup, expectedSteps := [.stateSlowerTailSetup] },
   { claim := .slowerTailRefinement, expectedSteps := [.deferSlowerTailRefinement] },
   { claim := .slowerTailDecreaseResult, expectedSteps := slowerTailDecreaseResultDependencySteps },
   { claim := .slowerTailCalculationScope, expectedSteps := [.recordSlowerTailCalculationScope] },
   { claim := .slowerTailAssessment, expectedSteps := slowerTailAssessmentDependencySteps },
   { claim := .velocityUpperBoundCalculation, expectedSteps := [.supplyVelocityUpperBoundCalculation] },
   { claim := .velocityUpperBoundAssessment, expectedSteps := velocityUpperBoundAssessmentDependencySteps },
   { claim := .hierarchyConvergenceOpen, expectedSteps := [.recordHierarchyConvergenceOpen] },
   { claim := .qualifiedVelocityAssessment, expectedSteps := qualifiedVelocityAssessmentDependencySteps },
   { claim := .quasiLocalSetup, expectedSteps := quasiLocalSetupDependencySteps },
   { claim := .quasiLocalCalculation, expectedSteps := [.supplyQuasiLocalExtensionCalculation] },
   { claim := .quasiLocalResult, expectedSteps := quasiLocalResultDependencySteps },
   { claim := .invariantRepresentationSetup, expectedSteps := invariantRepresentationSetupDependencySteps },
   { claim := .coneMeanCalculation, expectedSteps := [.supplyConeMeanCalculation] },
   { claim := .gAbelianInference, expectedSteps := [.supplyGAbelianInference] },
   { claim := .gAbelianResult, expectedSteps := gAbelianResultDependencySteps },
   { claim := .decompositionSetup, expectedSteps := decompositionSetupDependencySteps },
   { claim := .decompositionTheorem, expectedSteps := [.supplyDecompositionTheorem] },
   { claim := .decompositionResult, expectedSteps := decompositionResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .dynamicsSetup,
     expectedStatuses := [.definition] },
   { claim := .dynamicsConstruction,
     expectedStatuses := [.importedResult] },
   { claim := .dynamicsResult,
     expectedStatuses := [.logicalRule, .definition, .importedResult] },
   { claim := .localSetup,
     expectedStatuses := [.definition, .logicalRule, .importedResult] },
   { claim := .basisReductionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .basisReductionResult,
     expectedStatuses := [.paperDerivation, .definition, .logicalRule, .importedResult] },
   { claim := .differentialInequalityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .differentialInequalityResult,
     expectedStatuses := [.paperDerivation, .definition, .logicalRule, .importedResult] },
   { claim := .greenFunctionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .greenFunctionResult,
     expectedStatuses := [.paperDerivation, .definition, .logicalRule, .importedResult] },
   { claim := .contourEstimateCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .contourEstimateResult,
     expectedStatuses := [.paperDerivation, .definition, .logicalRule, .importedResult] },
   { claim := .localConeBound,
     expectedStatuses := [.logicalRule, .definition, .importedResult, .paperDerivation] },
   { claim := .physicalInterpretationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .finiteInformationVelocity,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .definition, .logicalRule, .importedResult] },
   { claim := .exactZeroScope,
     expectedStatuses := [.paperDerivation] },
   { claim := .finiteGroupVelocity,
     expectedStatuses := [.logicalRule, .definition, .importedResult, .paperDerivation, .interpretiveInference] },
   { claim := .exponentialTailSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .exponentialTailRefinement,
     expectedStatuses := [.deferredCalculation] },
   { claim := .exponentialTailConeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .deferredCalculation] },
   { claim := .exponentialTailInterpretationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .exponentialTailVelocity,
     expectedStatuses := [.interpretiveInference, .logicalRule, .physicalPrinciple, .deferredCalculation] },
   { claim := .exponentialTailCalculationScope,
     expectedStatuses := [.deferredCalculation] },
   { claim := .exponentialTailResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .deferredCalculation, .interpretiveInference] },
   { claim := .slowerTailSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .slowerTailRefinement,
     expectedStatuses := [.deferredCalculation] },
   { claim := .slowerTailDecreaseResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .deferredCalculation] },
   { claim := .slowerTailCalculationScope,
     expectedStatuses := [.deferredCalculation] },
   { claim := .slowerTailAssessment,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .deferredCalculation] },
   { claim := .velocityUpperBoundCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .velocityUpperBoundAssessment,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition, .importedResult, .interpretiveInference] },
   { claim := .hierarchyConvergenceOpen,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedVelocityAssessment,
     expectedStatuses := [.logicalRule, .definition, .importedResult, .paperDerivation, .interpretiveInference, .openObligation] },
   { claim := .quasiLocalSetup,
     expectedStatuses := [.definition, .logicalRule, .importedResult, .paperDerivation, .interpretiveInference] },
   { claim := .quasiLocalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .quasiLocalResult,
     expectedStatuses := [.logicalRule, .definition, .importedResult, .paperDerivation, .interpretiveInference] },
   { claim := .invariantRepresentationSetup,
     expectedStatuses := [.physicalPrinciple, .logicalRule, .definition, .importedResult, .paperDerivation, .interpretiveInference] },
   { claim := .coneMeanCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .gAbelianInference,
     expectedStatuses := [.paperDerivation] },
   { claim := .gAbelianResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .definition, .importedResult, .paperDerivation, .interpretiveInference] },
   { claim := .decompositionSetup,
     expectedStatuses := [.definition, .logicalRule, .physicalPrinciple, .importedResult, .paperDerivation, .interpretiveInference] },
   { claim := .decompositionTheorem,
     expectedStatuses := [.importedResult] },
   { claim := .decompositionResult,
     expectedStatuses := [.logicalRule, .definition, .physicalPrinciple, .importedResult, .paperDerivation, .interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .definition, .importedResult, .paperDerivation, .interpretiveInference, .physicalPrinciple, .deferredCalculation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .quasiLocalDynamics, expectedRoutes := [] },
   { route := .localCommutatorCone, expectedRoutes := [.quasiLocalDynamics] },
   { route := .exponentialTailExtension, expectedRoutes := [] },
   { route := .slowerTailAssessment, expectedRoutes := [] },
   { route := .velocityEstimateAssessment, expectedRoutes := [.localCommutatorCone] },
   { route := .quasiLocalAsymptoticAbelianness, expectedRoutes := [.localCommutatorCone] },
   { route := .gAbelianness, expectedRoutes := [.quasiLocalAsymptoticAbelianness] },
   { route := .invariantStateDecomposition, expectedRoutes := [.gAbelianness] },
   { route := .completeScopedResult, expectedRoutes := [.quasiLocalDynamics, .localCommutatorCone, .exponentialTailExtension, .slowerTailAssessment, .velocityEstimateAssessment, .quasiLocalAsymptoticAbelianness, .gAbelianness, .invariantStateDecomposition] }]

inductive BoundaryId where
  | exteriorConeSetupNotAsymptoticSuppression
  | finiteRangeInteractionNotCommutatorEstimate
  | exponentialSuppressionNotExactZero
  | actualFiniteSpinHamiltonianNotExactCone
  | exponentialPairDecayNotFiniteRange
  | finiteOriginRangeNotUniformWithoutTranslations
  | lawfulSpatialActionNotFaithful
  | zeroDimensionalCoordinatesNotExteriorDomain
  | finiteGroupVelocityNotUniversalLightSpeed
  | weakStateCorrelationNotOperatorNormBound
  | localConeBoundNotQuasiLocalExtension
  | exponentialTailNotRefinementClass
  | slowerTailNotRefinementClass
  | deferredTailContractNotDirectCone
  | asymptoticAbeliannessNotInvariantMean
  | improvingVelocityBoundsNotSharpLimit
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .exteriorConeSetupNotAsymptoticSuppression =>
      PaperFidelity.Separates
        (strictLocalExteriorConeSetup exteriorConeWithoutAsymptoticSuppression)
        (originalAsymptoticSuppression exteriorConeWithoutAsymptoticSuppression)
  | .finiteRangeInteractionNotCommutatorEstimate =>
      PaperFidelity.Separates
        (finiteRangeInteraction finiteRangeWithoutCommutatorEstimate)
        (commutatorEstimate finiteRangeWithoutCommutatorEstimate)
  | .exponentialSuppressionNotExactZero =>
      PaperFidelity.Separates
        (exponentiallySuppressedOutsideCone exponentiallySmallNonzeroCommutator)
        (exactlyZeroOutsideCone exponentiallySmallNonzeroCommutator)
  | .actualFiniteSpinHamiltonianNotExactCone =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.QuantumCommutator.TwoSpin.ActualSeparatedLocalHamiltonian
        (PhysicsLogic.Framework.QuantumCommutator.TwoSpin.ExactSeparatedCone 1 1)
  | .exponentialPairDecayNotFiniteRange =>
      PaperFidelity.Separates
        (CubicLatticeControls.scalarModel.LocalSelfAdjointInteractionAt .exponentialPair ∧
          CubicLatticeControls.geometry.TranslationInvariantAt .exponentialPair ∧
          CubicLatticeControls.geometry.TwoBodyExponentialDecreaseAt .exponentialPair 1)
        (CubicLatticeControls.geometry.FiniteRangeAt .exponentialPair)
  | .finiteOriginRangeNotUniformWithoutTranslations =>
      PaperFidelity.Separates
        (CubicLatticeControls.scalarModel.LocalSelfAdjointInteractionAt .originBlindLongRange ∧
          CubicLatticeControls.geometry.FiniteRangeAt .originBlindLongRange)
        (∀ center : Int,
          (CubicLatticeControls.scalarModel.interactionNeighborhood .originBlindLongRange center).Finite)
  | .lawfulSpatialActionNotFaithful =>
      PaperFidelity.Separates
        (CubicLatticeControls.geometry.TranslationInvariantAt .nearestNeighbor ∧
          CubicLatticeControls.geometry.FiniteRangeAt .nearestNeighbor ∧
          CubicLatticeControls.geometry.translateSite (fun _ => 1) 0 = 1)
        CubicLatticeControls.geometry.FaithfulSpatialActionAt
  | .zeroDimensionalCoordinatesNotExteriorDomain =>
      PaperFidelity.Separates
        (∀ displacement : LatticeDisplacement 0, LatticeDisplacement.length displacement = 0)
        (Nonempty (LatticeDisplacement.ExteriorPointAt 0 1))
  | .finiteGroupVelocityNotUniversalLightSpeed =>
      PaperFidelity.Separates
        (finiteInteractionDependentVelocities twoInteractionsWithDifferentVelocities)
        (universalVelocity twoInteractionsWithDifferentVelocities)
  | .weakStateCorrelationNotOperatorNormBound =>
      PaperFidelity.Separates
        (weakStateCorrelation weakStateCorrelationWithLargeOperatorNorm)
        (stateIndependentOperatorNormBound weakStateCorrelationWithLargeOperatorNorm)
  | .localConeBoundNotQuasiLocalExtension =>
      PaperFidelity.Separates
        (strictLocalConeBound strictLocalConeWithoutNormDensity)
        (quasiLocalNormApproximation strictLocalConeWithoutNormDensity)
  | .exponentialTailNotRefinementClass =>
      PaperFidelity.Separates
        (exponentialInteractionTail exponentialTailOutsideRefinementClass)
        (exponentialRefinementClassMembership exponentialTailOutsideRefinementClass)
  | .slowerTailNotRefinementClass =>
      PaperFidelity.Separates
        (slowerPowerLawInteractionTail slowerTailOutsideRefinementClass)
        (slowerTailRefinementClassMembership slowerTailOutsideRefinementClass)
  | .deferredTailContractNotDirectCone =>
      PaperFidelity.Separates
        (deferredTailCalculation tailWithoutAdmissibleSetupOrCone)
        (directTailConeResult tailWithoutAdmissibleSetupOrCone)
  | .asymptoticAbeliannessNotInvariantMean =>
      PaperFidelity.Separates
        (asymptoticallyAbelianInCone abelianConeWithoutInvariantMean)
        (invariantMeanEqualsProjection abelianConeWithoutInvariantMean)
  | .improvingVelocityBoundsNotSharpLimit =>
      PaperFidelity.Separates
        (improvingVelocityUpperBounds improvingBoundsWithPositiveAsymptoticGap)
        (hierarchyConvergesToTrueVelocity improvingBoundsWithPositiveAsymptoticGap)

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
  | exteriorConeSetupNotAsymptoticSuppression =>
      exact exterior_cone_setup_does_not_supply_original_asymptotic_suppression
  | finiteRangeInteractionNotCommutatorEstimate =>
      exact finite_range_assumption_does_not_supply_commutator_estimate
  | exponentialSuppressionNotExactZero =>
      exact exponentially_small_commutator_is_not_exact_zero
  | actualFiniteSpinHamiltonianNotExactCone =>
      exact actual_finite_spin_hamiltonian_does_not_imply_exact_cone
  | exponentialPairDecayNotFiniteRange =>
      exact CubicLatticeControls.original_exponential_decay_does_not_imply_finite_range
  | finiteOriginRangeNotUniformWithoutTranslations =>
      exact CubicLatticeControls.finite_origin_range_without_translation_invariance_is_not_uniform
  | lawfulSpatialActionNotFaithful =>
      exact CubicLatticeControls.lawful_spatial_action_need_not_be_faithful
  | zeroDimensionalCoordinatesNotExteriorDomain =>
      exact CubicLatticeControls.zero_dimensional_coordinates_do_not_supply_unbounded_exterior
  | finiteGroupVelocityNotUniversalLightSpeed =>
      exact finite_group_velocity_is_not_a_universal_light_speed
  | weakStateCorrelationNotOperatorNormBound =>
      exact state_level_weak_correlation_does_not_supply_operator_norm_bound
  | localConeBoundNotQuasiLocalExtension =>
      exact local_cone_bound_does_not_supply_quasi_local_extension
  | exponentialTailNotRefinementClass =>
      exact exponential_tail_does_not_supply_refinement_class_membership
  | slowerTailNotRefinementClass =>
      exact slower_tail_does_not_supply_refinement_class_membership
  | deferredTailContractNotDirectCone =>
      have witness := deferred_tail_contract_without_setup_has_no_direct_cone_result
      exact ⟨witness.2.1, witness.2.2⟩
  | asymptoticAbeliannessNotInvariantMean =>
      exact asymptotic_abelianness_does_not_supply_invariant_mean_lemma
  | improvingVelocityBoundsNotSharpLimit =>
      exact crude_upper_bounds_need_not_converge_to_true_velocity

theorem fidelity_certificate
    (context : SemanticContext)
    (quasiLocalDynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiLocalDynamics)
    (localCommutatorCone : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localCommutatorCone)
    (exponentialTailExtension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exponentialTailExtension)
    (slowerTailAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .slowerTailAssessment)
    (velocityEstimateAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .velocityEstimateAssessment)
    (quasiLocalAsymptoticAbelianness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiLocalAsymptoticAbelianness)
    (gAbelianness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gAbelianness)
    (invariantStateDecomposition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .invariantStateDecomposition)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | quasiLocalDynamics => exact quasiLocalDynamics
  | localCommutatorCone => exact localCommutatorCone
  | exponentialTailExtension => exact exponentialTailExtension
  | slowerTailAssessment => exact slowerTailAssessment
  | velocityEstimateAssessment => exact velocityEstimateAssessment
  | quasiLocalAsymptoticAbelianness => exact quasiLocalAsymptoticAbelianness
  | gAbelianness => exact gAbelianness
  | invariantStateDecomposition => exact invariantStateDecomposition
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.LiebRobinson1972
