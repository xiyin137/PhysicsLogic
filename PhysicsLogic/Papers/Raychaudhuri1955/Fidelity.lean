import PhysicsLogic.Papers.Raychaudhuri1955.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Raychaudhuri1955

All original source claims preserve equation-(11) congruence evolution, nonspinning time-scale formulas (13)-(16), independent contraction and no-zero assumptions, cosmological-constant freedom, finite-volume focusing, static and local-isotropy limitations, and qualified singularity interpretation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Raychaudhuri1955

open PhysicsLogic.Logic

namespace Fidelity

open CosmologyFramework.Countermodels
open NonspinningTimeScaleFormulaReadout.Countermodels

def expansionResultDependencySteps : List StepId :=
  [.deriveExpansionDynamics, .stateGeneralSetup, .supplyExpansionEquation,
   .interpretSourceTerms, .stateGeneralEvolutionScope]

def timeScaleSourceFormulaDependencySteps : List StepId :=
  [.retainTimeScaleSourceFormula, .deriveExpansionDynamics, .stateGeneralSetup,
   .supplyExpansionEquation, .interpretSourceTerms, .stateGeneralEvolutionScope,
   .stateComparisonSetup, .supplyTimeScaleCalculation]

def comparisonResultDependencySteps : List StepId :=
  [.deriveComparisonResult, .deriveExpansionDynamics, .stateGeneralSetup,
   .supplyExpansionEquation, .interpretSourceTerms, .stateGeneralEvolutionScope,
   .stateComparisonSetup, .supplyTimeScaleCalculation, .interpretMaximalTimeScale]

def lambdaResultDependencySteps : List StepId :=
  [.deriveLambdaFreedomAssessment, .deriveComparisonResult, .deriveExpansionDynamics,
   .stateGeneralSetup, .supplyExpansionEquation, .interpretSourceTerms,
   .stateGeneralEvolutionScope, .stateComparisonSetup, .supplyTimeScaleCalculation,
   .interpretMaximalTimeScale, .stateLambdaFreedomSetup, .supplyLambdaFreedomCalculation,
   .supplyLambdaFreedomInterpretation]

def focusingResultDependencySteps : List StepId :=
  [.deriveFinitePastSingularity, .deriveExpansionDynamics, .stateGeneralSetup,
   .supplyExpansionEquation, .interpretSourceTerms, .stateGeneralEvolutionScope,
   .stateFocusingSetup, .supplyNonpositiveEvolution, .supplyFinitePastCollapse,
   .interpretVolumeCollapse, .interpretInitialSingularity]

def sharedFocusingResultDependencySteps : List StepId :=
  [.realizeSharedFocusing, .deriveFinitePastSingularity, .deriveExpansionDynamics,
   .stateGeneralSetup, .supplyExpansionEquation, .interpretSourceTerms,
   .stateGeneralEvolutionScope, .stateFocusingSetup, .supplyNonpositiveEvolution,
   .supplyFinitePastCollapse, .interpretVolumeCollapse, .interpretInitialSingularity]

def staticResultDependencySteps : List StepId :=
  [.deriveStaticAssessment, .deriveExpansionDynamics, .stateGeneralSetup,
   .supplyExpansionEquation, .interpretSourceTerms, .stateGeneralEvolutionScope,
   .stateStaticSetup, .supplyStaticBalance, .supplyGlobalClassification]

def isotropyResultDependencySteps : List StepId :=
  [.deriveLocalSpatialIsotropy, .deriveExpansionDynamics, .stateGeneralSetup,
   .supplyExpansionEquation, .interpretSourceTerms, .stateGeneralEvolutionScope,
   .stateIsotropicExpansion, .supplySpatialCurvature, .interpretSpatialIsotropy]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveExpansionDynamics, .stateGeneralSetup,
   .supplyExpansionEquation, .interpretSourceTerms, .stateGeneralEvolutionScope,
   .deriveComparisonResult, .stateComparisonSetup, .supplyTimeScaleCalculation,
   .interpretMaximalTimeScale, .deriveLambdaFreedomAssessment, .stateLambdaFreedomSetup,
   .supplyLambdaFreedomCalculation, .supplyLambdaFreedomInterpretation,
   .deriveFinitePastSingularity, .stateFocusingSetup, .supplyNonpositiveEvolution,
   .supplyFinitePastCollapse, .interpretVolumeCollapse, .interpretInitialSingularity,
   .deriveStaticAssessment, .stateStaticSetup, .supplyStaticBalance,
   .supplyGlobalClassification, .deriveLocalSpatialIsotropy, .stateIsotropicExpansion,
   .supplySpatialCurvature, .interpretSpatialIsotropy, .statePaperScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .generalSetup, expectedSteps := [.stateGeneralSetup] },
   { claim := .expansionEquation, expectedSteps := [.supplyExpansionEquation] },
   { claim := .sourceTerms, expectedSteps := [.interpretSourceTerms] },
   { claim := .evolutionScope, expectedSteps := [.stateGeneralEvolutionScope] },
   { claim := .expansionResult, expectedSteps := expansionResultDependencySteps },
   { claim := .comparisonSetup, expectedSteps := [.stateComparisonSetup] },
   { claim := .timeScaleCalculation, expectedSteps := [.supplyTimeScaleCalculation] },
   { claim := .timeScaleSourceFormula, expectedSteps := timeScaleSourceFormulaDependencySteps },
   { claim := .maximalInterpretation, expectedSteps := [.interpretMaximalTimeScale] },
   { claim := .comparisonResult, expectedSteps := comparisonResultDependencySteps },
   { claim := .lambdaSetup, expectedSteps := [.stateLambdaFreedomSetup] },
   { claim := .lambdaCalculation, expectedSteps := [.supplyLambdaFreedomCalculation] },
   { claim := .lambdaInterpretation, expectedSteps := [.supplyLambdaFreedomInterpretation] },
   { claim := .lambdaResult, expectedSteps := lambdaResultDependencySteps },
   { claim := .focusingSetup, expectedSteps := [.stateFocusingSetup] },
   { claim := .nonpositiveEvolution, expectedSteps := [.supplyNonpositiveEvolution] },
   { claim := .finitePastCollapse, expectedSteps := [.supplyFinitePastCollapse] },
   { claim := .focusingInterpretation, expectedSteps := [.interpretVolumeCollapse] },
   { claim := .singularityInterpretation, expectedSteps := [.interpretInitialSingularity] },
   { claim := .focusingResult, expectedSteps := focusingResultDependencySteps },
   { claim := .sharedFocusingResult, expectedSteps := sharedFocusingResultDependencySteps },
   { claim := .staticSetup, expectedSteps := [.stateStaticSetup] },
   { claim := .staticBalance, expectedSteps := [.supplyStaticBalance] },
   { claim := .staticClassification, expectedSteps := [.supplyGlobalClassification] },
   { claim := .staticResult, expectedSteps := staticResultDependencySteps },
   { claim := .isotropySetup, expectedSteps := [.stateIsotropicExpansion] },
   { claim := .spatialCurvature, expectedSteps := [.supplySpatialCurvature] },
   { claim := .spatialInterpretation, expectedSteps := [.interpretSpatialIsotropy] },
   { claim := .isotropyResult, expectedSteps := isotropyResultDependencySteps },
   { claim := .scope, expectedSteps := [.statePaperScope] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .generalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .expansionEquation,
     expectedStatuses := [.paperDerivation] },
   { claim := .sourceTerms,
     expectedStatuses := [.interpretiveInference] },
   { claim := .evolutionScope,
     expectedStatuses := [.openObligation] },
   { claim := .expansionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .comparisonSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .timeScaleCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .timeScaleSourceFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .maximalInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .comparisonResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .lambdaSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .lambdaCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .lambdaInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .lambdaResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .focusingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .nonpositiveEvolution,
     expectedStatuses := [.paperDerivation] },
   { claim := .finitePastCollapse,
     expectedStatuses := [.paperDerivation] },
   { claim := .focusingInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .singularityInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .focusingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .sharedFocusingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .staticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .staticBalance,
     expectedStatuses := [.paperDerivation] },
   { claim := .staticClassification,
     expectedStatuses := [.interpretiveInference] },
   { claim := .staticResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation] },
   { claim := .isotropySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .spatialCurvature,
     expectedStatuses := [.paperDerivation] },
   { claim := .spatialInterpretation,
     expectedStatuses := [.importedResult] },
   { claim := .isotropyResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation, .importedResult] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference, .openObligation, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .expansionDynamics, expectedRoutes := [] },
   { route := .nonspinningTimeScale, expectedRoutes := [.expansionDynamics] },
   { route := .lambdaFreedomAssessment, expectedRoutes := [.nonspinningTimeScale] },
   { route := .zeroLambdaFocusing, expectedRoutes := [.expansionDynamics] },
   { route := .staticAssessment, expectedRoutes := [.expansionDynamics] },
   { route := .localSpatialIsotropy, expectedRoutes := [.expansionDynamics] },
   { route := .scope, expectedRoutes := [] },
   { route := .completeResult, expectedRoutes := [.expansionDynamics, .nonspinningTimeScale, .lambdaFreedomAssessment, .zeroLambdaFocusing, .staticAssessment, .localSpatialIsotropy, .scope] }]

inductive BoundaryId where
  | regularConservationNotZeroVolumeEquation
  | namedTimeScaleComparisonNotPrintedEquations
  | generalCongruenceSetupNotExpansionEquation
  | zeroLambdaNonnegativeSourcesNotContraction
  | finiteVolumeCollapseNotCurvatureDivergence
  | rotationNotNonpositiveExpansionEvolution
  | fixedComparisonDataNotNoIntermediateZero
  | lambdaTimeExtensionNotAnisotropyCause
  | localStaticBalanceNotGlobalStaticity
  | isotropicExpansionNotSpatialCurvatureBridge
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .regularConservationNotZeroVolumeEquation =>
      PaperFidelity.Separates
        (RegularConservationAndZeroBoundaryAt regularConservationWithZeroBoundary)
        (ConservationImposedAtZeroVolume regularConservationWithZeroBoundary)
  | .namedTimeScaleComparisonNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedTimeScaleComparisonAt wrongNamedComparison)
        wrongNamedComparison.SourceFormulaAt
  | .generalCongruenceSetupNotExpansionEquation =>
      PaperFidelity.Separates
        congruenceSetupWithoutExpansionEquation.HasGeneralCongruenceSetup
        congruenceSetupWithoutExpansionEquation.RetainsEquationEleven
  | .zeroLambdaNonnegativeSourcesNotContraction =>
      PaperFidelity.Separates
        congruenceSetupWithoutExpansionEquation.HasZeroLambdaNonnegativeSources
        congruenceSetupWithoutExpansionEquation.HasPastContraction
  | .finiteVolumeCollapseNotCurvatureDivergence =>
      PaperFidelity.Separates
        finiteVolumeCollapseWithoutCurvatureDivergence.HasFinitePastVolumeCollapse
        finiteVolumeCollapseWithoutCurvatureDivergence.HasCurvatureDivergence
  | .rotationNotNonpositiveExpansionEvolution =>
      PaperFidelity.Separates
        (0 ≤ (0 : Real) ∧ 0 ≤ (0 : Real) ∧ 0 < (1 : Real))
        (((0 : Real) - 4 * Real.pi * 0 - 0 + 2 * 1) / 3 ≤ 0)
  | .fixedComparisonDataNotNoIntermediateZero =>
      PaperFidelity.Separates
        fixedComparisonWithoutNoIntermediateZero.HasFixedNonspinningComparisonData
        fixedComparisonWithoutNoIntermediateZero.HasNoIntermediateVolumeZero
  | .lambdaTimeExtensionNotAnisotropyCause =>
      PaperFidelity.Separates
        largerLambdaWithoutAnisotropyCause.HasLongerTimeFromLambdaFreedom
        largerLambdaWithoutAnisotropyCause.AnisotropyItselfLengthensTime
  | .localStaticBalanceNotGlobalStaticity =>
      PaperFidelity.Separates
        localStaticBalanceWithoutGlobalStaticity.HasLocalStaticBalance
        localStaticBalanceWithoutGlobalStaticity.HasGlobalStaticity
  | .isotropicExpansionNotSpatialCurvatureBridge =>
      PaperFidelity.Separates
        isotropicExpansionWithoutCurvatureBridge.HasIsotropicExpansionSetup
        isotropicExpansionWithoutCurvatureBridge.HasSpatialCurvatureBridge

set_option maxRecDepth 1100000 in
set_option maxHeartbeats 850000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | regularConservationNotZeroVolumeEquation =>
      exact regular_density_conservation_does_not_extend_to_zero_volume
  | namedTimeScaleComparisonNotPrintedEquations =>
      exact named_time_scale_comparison_does_not_supply_equations_thirteen_through_sixteen
  | generalCongruenceSetupNotExpansionEquation =>
      exact general_setup_does_not_supply_the_expansion_equation
  | zeroLambdaNonnegativeSourcesNotContraction =>
      exact zero_lambda_and_nonnegative_sources_do_not_supply_contraction
  | finiteVolumeCollapseNotCurvatureDivergence =>
      exact finite_volume_collapse_does_not_establish_curvature_divergence
  | rotationNotNonpositiveExpansionEvolution =>
      have witness := nonnegative_density_and_anisotropy_do_not_force_nonpositive_equation_11_with_rotation
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        not_le_of_gt witness.2.2.2⟩
  | fixedComparisonDataNotNoIntermediateZero =>
      exact fixed_comparison_data_do_not_replace_the_no_zero_condition
  | lambdaTimeExtensionNotAnisotropyCause =>
      exact a_larger_lambda_can_lengthen_time_without_anisotropy_being_the_cause
  | localStaticBalanceNotGlobalStaticity =>
      exact local_static_balance_does_not_establish_global_staticity
  | isotropicExpansionNotSpatialCurvatureBridge =>
      exact isotropic_expansion_setup_does_not_supply_the_curvature_bridge

theorem fidelity_certificate
    {T : RaychaudhuriTypes}
    (context : SemanticContext T)
    (expansionDynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .expansionDynamics)
    (nonspinningTimeScale : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonspinningTimeScale)
    (lambdaFreedomAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lambdaFreedomAssessment)
    (zeroLambdaFocusing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroLambdaFocusing)
    (staticAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .staticAssessment)
    (localSpatialIsotropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localSpatialIsotropy)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    (completeResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | expansionDynamics => exact expansionDynamics
  | nonspinningTimeScale => exact nonspinningTimeScale
  | lambdaFreedomAssessment => exact lambdaFreedomAssessment
  | zeroLambdaFocusing => exact zeroLambdaFocusing
  | staticAssessment => exact staticAssessment
  | localSpatialIsotropy => exact localSpatialIsotropy
  | scope => exact scope
  | completeResult => exact completeResult

end Fidelity

end PhysicsLogic.Papers.Raychaudhuri1955
