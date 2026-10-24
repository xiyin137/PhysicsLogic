import PhysicsLogic.Papers.GubserKlebanovPolyakov1998.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for GubserKlebanovPolyakov1998

The original boundary generating-functional conjecture, regular bulk extension, printed massless flux and massive string formulas, quadratic scope, protected operators, excitation regime, and independent absorption evidence remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GubserKlebanovPolyakov1998

open PhysicsLogic.Logic

universe uSource uOperator uBulkField uBulkSolution uVariation uBoundaryPoint uAsymptoticVector

namespace Fidelity

open CorrelatorFramework.Countermodels

def boundaryDictionaryDependencySteps : List StepId :=
  [.deriveSharedBoundaryDictionary, .stateD3Setup, .proposeFunctionalEquality,
   .stateSourceGeneratingRole, .stateDifferentiationCalculation]

def controlledApproximationDependencySteps : List StepId :=
  [.deriveControlledApproximation, .deriveSharedBoundaryDictionary, .stateD3Setup,
   .proposeFunctionalEquality, .stateSourceGeneratingRole,
   .stateDifferentiationCalculation, .stateLargeNScope]

def conformalSymmetryDependencySteps : List StepId :=
  [.deriveBoundaryConformalSymmetry, .stateAsymptoticCalculation]

def masslessFormulaDependencySteps : List StepId :=
  [.deriveMasslessFluxFormula, .stateMasslessFluxCalculation]

def masslessResultDependencySteps : List StepId :=
  [.deriveMasslessTwoPointScaling, .deriveSharedBoundaryDictionary, .stateD3Setup,
   .proposeFunctionalEquality, .stateSourceGeneratingRole,
   .stateDifferentiationCalculation, .stateMasslessSetup,
   .stateMasslessFluxCalculation, .deriveMasslessFluxFormula,
   .stateQuadraticScope]

def centralChargeResultDependencySteps : List StepId :=
  [.deriveCentralCharge, .deriveBoundaryConformalSymmetry,
   .stateAsymptoticCalculation, .deriveMasslessTwoPointScaling,
   .deriveSharedBoundaryDictionary, .stateD3Setup, .proposeFunctionalEquality,
   .stateSourceGeneratingRole, .stateDifferentiationCalculation,
   .stateMasslessSetup, .stateMasslessFluxCalculation, .deriveMasslessFluxFormula,
   .stateQuadraticScope, .stateStressSetup, .identifyGravitonWithMinimalScalar,
   .stateStressNormalization]

def partialWaveResultDependencySteps : List StepId :=
  [.deriveProtectedPartialWaveDimensions, .deriveSharedBoundaryDictionary,
   .stateD3Setup, .proposeFunctionalEquality, .stateSourceGeneratingRole,
   .stateDifferentiationCalculation, .statePartialWaveCalculation]

def massiveFormulaDependencySteps : List StepId :=
  [.deriveMassiveStringSourceFormula, .stateMassiveWaveCalculation]

def massiveResultDependencySteps : List StepId :=
  [.deriveMassiveDimensionPrediction, .deriveSharedBoundaryDictionary,
   .stateD3Setup, .proposeFunctionalEquality, .stateSourceGeneratingRole,
   .stateDifferentiationCalculation, .stateMassiveWaveCalculation,
   .deriveMassiveStringSourceFormula, .stateStrongCouplingApproximation,
   .restrictToModerateLevel, .stateAsymptoticAccuracy]

def legFactorOpenDependencySteps : List StepId :=
  [.retainLegFactorObligation, .stateMassiveScopeAssessment]

def highExcitationExcludedDependencySteps : List StepId :=
  [.excludeArbitraryExcitation, .stateMassiveScopeAssessment]

def higherPointsDeferredDependencySteps : List StepId :=
  [.retainHigherPointDeferral, .stateMassiveScopeAssessment,
   .stateFutureProgramAssessment]

def masslessProtectionExpectationDependencySteps : List StepId :=
  [.recordMasslessProtectionExpectation, .stateFutureProgramAssessment]

def multipletExtensionExpectationDependencySteps : List StepId :=
  [.recordMultipletExtensionExpectation, .stateFutureProgramAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .d3Setup, expectedSteps := [.stateD3Setup] },
   { claim := .sourceSetup, expectedSteps := [.stateBoundarySourceSetup] },
   { claim := .functionalProposal, expectedSteps := [.proposeFunctionalEquality] },
   { claim := .sourceGeneration, expectedSteps := [.stateSourceGeneratingRole] },
   { claim := .differentiationCalculation, expectedSteps := [.stateDifferentiationCalculation] },
   { claim := .boundaryDictionary, expectedSteps := boundaryDictionaryDependencySteps },
   { claim := .largeNScope, expectedSteps := [.stateLargeNScope] },
   { claim := .controlledApproximation, expectedSteps := controlledApproximationDependencySteps },
   { claim := .asymptoticCalculation, expectedSteps := [.stateAsymptoticCalculation] },
   { claim := .conformalSymmetry, expectedSteps := conformalSymmetryDependencySteps },
   { claim := .masslessSetup, expectedSteps := [.stateMasslessSetup] },
   { claim := .masslessCalculation, expectedSteps := [.stateMasslessFluxCalculation] },
   { claim := .masslessFormula, expectedSteps := masslessFormulaDependencySteps },
   { claim := .quadraticScope, expectedSteps := [.stateQuadraticScope] },
   { claim := .masslessResult, expectedSteps := masslessResultDependencySteps },
   { claim := .stressSetup, expectedSteps := [.stateStressSetup] },
   { claim := .gravitonIdentification, expectedSteps := [.identifyGravitonWithMinimalScalar] },
   { claim := .stressNormalization, expectedSteps := [.stateStressNormalization] },
   { claim := .absorptionAgreement, expectedSteps := [.importAbsorptionComparison] },
   { claim := .centralChargeResult, expectedSteps := centralChargeResultDependencySteps },
   { claim := .partialWaveCalculation, expectedSteps := [.statePartialWaveCalculation] },
   { claim := .partialWaveResult, expectedSteps := partialWaveResultDependencySteps },
   { claim := .massiveCalculation, expectedSteps := [.stateMassiveWaveCalculation] },
   { claim := .massiveFormula, expectedSteps := massiveFormulaDependencySteps },
   { claim := .dimensionApproximation, expectedSteps := [.stateStrongCouplingApproximation] },
   { claim := .moderateLevel, expectedSteps := [.restrictToModerateLevel] },
   { claim := .accurateAsymptotic, expectedSteps := [.stateAsymptoticAccuracy] },
   { claim := .massiveResult, expectedSteps := massiveResultDependencySteps },
   { claim := .massiveScope, expectedSteps := [.stateMassiveScopeAssessment] },
   { claim := .futureScope, expectedSteps := [.stateFutureProgramAssessment] },
   { claim := .legFactorOpen, expectedSteps := legFactorOpenDependencySteps },
   { claim := .highExcitationExcluded, expectedSteps := highExcitationExcludedDependencySteps },
   { claim := .higherPointsDeferred, expectedSteps := higherPointsDeferredDependencySteps },
   { claim := .masslessProtectionExpectation, expectedSteps := masslessProtectionExpectationDependencySteps },
   { claim := .multipletExtensionExpectation, expectedSteps := multipletExtensionExpectationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .d3Setup, expectedStatuses := [.physicalPrinciple] },
   { claim := .sourceSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .functionalProposal, expectedStatuses := [.conjecture] },
   { claim := .sourceGeneration, expectedStatuses := [.definition] },
   { claim := .differentiationCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .boundaryDictionary, expectedStatuses := [.logicalRule, .physicalPrinciple, .conjecture, .definition, .paperDerivation] },
   { claim := .largeNScope, expectedStatuses := [.controlledApproximation] },
   { claim := .controlledApproximation, expectedStatuses := [.logicalRule, .physicalPrinciple, .conjecture, .definition, .paperDerivation,
       .controlledApproximation] },
   { claim := .asymptoticCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .conformalSymmetry, expectedStatuses := [.paperDerivation] },
   { claim := .masslessSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .masslessCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .masslessFormula, expectedStatuses := [.paperDerivation] },
   { claim := .quadraticScope, expectedStatuses := [.controlledApproximation] },
   { claim := .masslessResult, expectedStatuses := [.logicalRule, .physicalPrinciple, .conjecture, .definition, .paperDerivation,
       .controlledApproximation] },
   { claim := .stressSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .gravitonIdentification, expectedStatuses := [.paperDerivation] },
   { claim := .stressNormalization, expectedStatuses := [.paperDerivation] },
   { claim := .absorptionAgreement, expectedStatuses := [.importedResult] },
   { claim := .centralChargeResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .conjecture, .definition,
       .controlledApproximation] },
   { claim := .partialWaveCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .partialWaveResult, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .conjecture, .definition] },
   { claim := .massiveCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .massiveFormula, expectedStatuses := [.paperDerivation] },
   { claim := .dimensionApproximation, expectedStatuses := [.controlledApproximation] },
   { claim := .moderateLevel, expectedStatuses := [.controlledApproximation] },
   { claim := .accurateAsymptotic, expectedStatuses := [.controlledApproximation] },
   { claim := .massiveResult, expectedStatuses := [.logicalRule, .physicalPrinciple, .conjecture, .definition, .paperDerivation,
       .controlledApproximation] },
   { claim := .massiveScope, expectedStatuses := [.openObligation] },
   { claim := .futureScope, expectedStatuses := [.openObligation] },
   { claim := .legFactorOpen, expectedStatuses := [.openObligation] },
   { claim := .highExcitationExcluded, expectedStatuses := [.controlledApproximation, .openObligation] },
   { claim := .higherPointsDeferred, expectedStatuses := [.deferredCalculation, .openObligation] },
   { claim := .masslessProtectionExpectation, expectedStatuses := [.authorExpectation, .openObligation] },
   { claim := .multipletExtensionExpectation, expectedStatuses := [.authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .boundaryDictionary, expectedRoutes := [] },
   { route := .asymptoticSymmetry, expectedRoutes := [] },
   { route := .masslessScalar, expectedRoutes := [.boundaryDictionary] },
   { route := .stressTensor, expectedRoutes := [.asymptoticSymmetry, .masslessScalar] },
   { route := .absorptionCheck, expectedRoutes := [] },
   { route := .higherPartialWaves, expectedRoutes := [.boundaryDictionary] },
   { route := .massiveStrings, expectedRoutes := [.boundaryDictionary] },
   { route := .programScope, expectedRoutes := [] }]

inductive BoundaryId where
  | sharedBoundaryProfileNotBulkEquation
  | namedMasslessScalingNotPrintedFlux
  | namedMassiveDimensionNotSourceFormula
  | quadraticTwoPointNotThreePoint
  | selectedProtectionNotUniversalProtection
  | moderateLevelNotArbitraryExcitation
  | jointReliabilityNotFunctionalDictionary
  | centralChargeNormalizationNotAbsorptionAgreement
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .sharedBoundaryProfileNotBulkEquation =>
      PaperFidelity.Separates
        (sharedBoundaryWithoutSpuriousBulkSolution.HasSharedBoundaryProfile ∧ sharedBoundaryWithoutSpuriousBulkSolution.HasRegularBulkSolution)
        (sharedBoundaryWithoutSpuriousBulkSolution.HasSpuriousBulkSolution)
  | .namedMasslessScalingNotPrintedFlux =>
      PaperFidelity.Separates
        (hasNamedMasslessScalingOutputs wrongMasslessFluxFormulaModel)
        (retainsEquationsTwentyThroughTwentyTwo wrongMasslessFluxFormulaModel)
  | .namedMassiveDimensionNotSourceFormula =>
      PaperFidelity.Separates
        (hasNamedMassiveDimensionOutputs wrongMassiveStringFormulaModel)
        (retainsMassiveStringSourceFormulas wrongMassiveStringFormulaModel)
  | .quadraticTwoPointNotThreePoint =>
      PaperFidelity.Separates
        (supportedCorrelatorOrder 2)
        (supportedCorrelatorOrder 3)
  | .selectedProtectionNotUniversalProtection =>
      PaperFidelity.Separates
        (selectedProtectionWithoutUniversalProtection.HasSelectedMasslessProtection)
        (selectedProtectionWithoutUniversalProtection.HasUniversalMasslessProtection)
  | .moderateLevelNotArbitraryExcitation =>
      PaperFidelity.Separates
        (reliableExcitationLevel 4)
        (reliableExcitationLevel 100)
  | .jointReliabilityNotFunctionalDictionary =>
      PaperFidelity.Separates
        (reliableRegimesWithoutFunctionalDictionary.HasJointRegimeReliability)
        (reliableRegimesWithoutFunctionalDictionary.HasGeneratingFunctionalDictionary)
  | .centralChargeNormalizationNotAbsorptionAgreement =>
      PaperFidelity.Separates
        (normalizedCentralChargeWithoutAbsorptionComparison.HasCentralChargeNormalization)
        (normalizedCentralChargeWithoutAbsorptionComparison.HasIndependentAbsorptionAgreement)

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | sharedBoundaryProfileNotBulkEquation =>
      exact by have w := common_boundary_profile_does_not_select_a_physical_bulk_solution; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | namedMasslessScalingNotPrintedFlux =>
      exact named_massless_scaling_outputs_do_not_supply_equations_twenty_through_twenty_two
  | namedMassiveDimensionNotSourceFormula =>
      exact named_massive_dimension_outputs_do_not_supply_source_formulas
  | quadraticTwoPointNotThreePoint =>
      exact quadratic_action_supports_two_point_but_not_three_point_data
  | selectedProtectionNotUniversalProtection =>
      exact selected_massless_protection_does_not_prove_universal_protection
  | moderateLevelNotArbitraryExcitation =>
      exact moderate_level_control_does_not_extend_to_arbitrary_excitation
  | jointReliabilityNotFunctionalDictionary =>
      exact joint_regime_reliability_does_not_prove_functional_dictionary
  | centralChargeNormalizationNotAbsorptionAgreement =>
      exact stress_tensor_normalization_does_not_require_absorption_agreement

theorem fidelity_certificate
    {Source : Type uSource} {Operator : Type uOperator}
    {BulkField : Type uBulkField} {BulkSolution : Type uBulkSolution}
    {Variation : Type uVariation} {BoundaryPoint : Type uBoundaryPoint}
    {AsymptoticVector : Type uAsymptoticVector}
    (context : SemanticContext Source Operator BulkField BulkSolution
      Variation BoundaryPoint AsymptoticVector)
    (boundaryDictionary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryDictionary)
    (asymptoticSymmetry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .asymptoticSymmetry)
    (masslessScalar : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .masslessScalar)
    (stressTensor : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stressTensor)
    (absorptionCheck : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .absorptionCheck)
    (higherPartialWaves : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherPartialWaves)
    (massiveStrings : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .massiveStrings)
    (programScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .programScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | boundaryDictionary => exact boundaryDictionary
  | asymptoticSymmetry => exact asymptoticSymmetry
  | masslessScalar => exact masslessScalar
  | stressTensor => exact stressTensor
  | absorptionCheck => exact absorptionCheck
  | higherPartialWaves => exact higherPartialWaves
  | massiveStrings => exact massiveStrings
  | programScope => exact programScope

end Fidelity

end PhysicsLogic.Papers.GubserKlebanovPolyakov1998
