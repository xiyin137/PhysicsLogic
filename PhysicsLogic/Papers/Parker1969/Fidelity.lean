import PhysicsLogic.Papers.Parker1969.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Parker 1969

Canonical quantization, explicit Bogoliubov formulas, positive particle
production, physically selected particle operators, conformal species scope,
adiabatic approximation, infinite-volume inequivalence, and heuristic
cosmological feedback have distinct logical and epistemic roles.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Parker1969

open PhysicsLogic.Logic

namespace Fidelity

def canonicalQuantizationDependencySteps : List StepId :=
  [.deriveCanonicalResult, .stateCanonicalSetup,
    .supplyCanonicalCalculation]

def spinStatisticsDependencySteps : List StepId :=
  [.deriveStatisticsResult] ++ canonicalQuantizationDependencySteps ++
    [.stateStatisticsSetup, .supplyStatisticsCalculation]

def bogoliubovValueFormulaDependencySteps : List StepId :=
  [.deriveBogoliubovValueFormula] ++ canonicalQuantizationDependencySteps ++
    [.stateBogoliubovSetup, .supplyBogoliubovCalculation]

def bogoliubovParticleCreationDependencySteps : List StepId :=
  [.deriveBogoliubovResult] ++ canonicalQuantizationDependencySteps ++
    [.stateBogoliubovSetup, .supplyBogoliubovCalculation,
      .deriveBogoliubovValueFormula, .stateBogoliubovInterpretation]

def infiniteVolumeDependencySteps : List StepId :=
  [.deriveInfiniteResult] ++ bogoliubovParticleCreationDependencySteps ++
    [.stateInfiniteSetup, .supplyInfiniteCalculation]

def adiabaticInvarianceDependencySteps : List StepId :=
  [.deriveAdiabaticResult, .stateAdiabaticSetup,
    .supplyAdiabaticCalculation]

def physicalParticleSelectionDependencySteps : List StepId :=
  [.derivePhysicalParticleSelection, .stateParticleSetup,
    .stateMinimizationPostulate, .supplyParticleCalculation]

def particleDefinitionDependencySteps : List StepId :=
  [.deriveParticleResult, .stateParticleSetup,
    .stateMinimizationPostulate, .derivePhysicalParticleSelection,
    .supplyParticleCalculation]

def descriptionRelativeParticleContentDependencySteps : List StepId :=
  [.deriveParticleContentRelativity, .deriveCanonicalResult,
    .stateCanonicalSetup, .supplyCanonicalCalculation,
    .stateBogoliubovSetup, .deriveBogoliubovResult,
    .supplyBogoliubovCalculation, .deriveBogoliubovValueFormula,
    .stateBogoliubovInterpretation, .derivePhysicalParticleSelection,
    .stateParticleSetup, .stateMinimizationPostulate,
    .supplyParticleCalculation, .stateParticleContentInterpretation]

def radiationNoCreationDependencySteps : List StepId :=
  [.deriveRadiationResult] ++ physicalParticleSelectionDependencySteps ++
    [.stateRadiationSetup, .supplyRadiationCalculation]

def dustNoCreationDependencySteps : List StepId :=
  [.deriveDustResult] ++ physicalParticleSelectionDependencySteps ++
    [.stateDustSetup, .supplyDustCalculation]

def boundedConformalNoCreationDependencySteps : List StepId :=
  [.deriveConformalBoundedResult, .stateConformalSetup,
    .supplyConformalCalculation]

def interpretedConformalNoCreationDependencySteps : List StepId :=
  [.deriveConformalResult] ++ boundedConformalNoCreationDependencySteps ++
    [.stateConformalInterpretation]

def heuristicFeedbackDependencySteps : List StepId :=
  [.deriveFeedbackResult] ++ radiationNoCreationDependencySteps ++
    [.deriveDustResult, .stateDustSetup, .supplyDustCalculation,
      .stateFeedbackSetup, .stateFeedbackHypotheses,
      .supplyFeedbackCalculation]

def presentUniverseApproximationDependencySteps : List StepId :=
  [.derivePresentResult] ++ dustNoCreationDependencySteps ++
    interpretedConformalNoCreationDependencySteps ++
    [.statePresentSetup, .supplyPresentApproximation]

def completeScopedPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveCanonicalResult,
    .stateCanonicalSetup, .supplyCanonicalCalculation,
    .deriveStatisticsResult, .stateStatisticsSetup,
    .supplyStatisticsCalculation, .deriveBogoliubovResult,
    .stateBogoliubovSetup, .supplyBogoliubovCalculation,
    .deriveBogoliubovValueFormula, .stateBogoliubovInterpretation,
    .deriveParticleContentRelativity, .derivePhysicalParticleSelection,
    .stateParticleSetup, .stateMinimizationPostulate,
    .supplyParticleCalculation, .stateParticleContentInterpretation,
    .deriveInfiniteResult, .stateInfiniteSetup,
    .supplyInfiniteCalculation, .deriveAdiabaticResult,
    .stateAdiabaticSetup, .supplyAdiabaticCalculation,
    .deriveParticleResult, .deriveRadiationResult,
    .stateRadiationSetup, .supplyRadiationCalculation,
    .deriveDustResult, .stateDustSetup, .supplyDustCalculation,
    .deriveConformalResult, .deriveConformalBoundedResult,
    .stateConformalSetup, .supplyConformalCalculation,
    .stateConformalInterpretation, .deriveFeedbackResult,
    .stateFeedbackSetup, .stateFeedbackHypotheses,
    .supplyFeedbackCalculation, .derivePresentResult,
    .statePresentSetup, .supplyPresentApproximation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .canonicalSetup,
     expectedSteps := [.stateCanonicalSetup] },
   { claim := .canonicalCalculation,
     expectedSteps := [.supplyCanonicalCalculation] },
   { claim := .canonicalResult,
     expectedSteps := canonicalQuantizationDependencySteps },
   { claim := .statisticsSetup,
     expectedSteps := [.stateStatisticsSetup] },
   { claim := .statisticsCalculation,
     expectedSteps := [.supplyStatisticsCalculation] },
   { claim := .statisticsResult,
     expectedSteps := spinStatisticsDependencySteps },
   { claim := .bogoliubovSetup,
     expectedSteps := [.stateBogoliubovSetup] },
   { claim := .bogoliubovCalculation,
     expectedSteps := [.supplyBogoliubovCalculation] },
   { claim := .bogoliubovValueFormula,
     expectedSteps := bogoliubovValueFormulaDependencySteps },
   { claim := .bogoliubovInterpretation,
     expectedSteps := [.stateBogoliubovInterpretation] },
   { claim := .bogoliubovResult,
     expectedSteps := bogoliubovParticleCreationDependencySteps },
   { claim := .infiniteSetup, expectedSteps := [.stateInfiniteSetup] },
   { claim := .infiniteCalculation,
     expectedSteps := [.supplyInfiniteCalculation] },
   { claim := .infiniteResult,
     expectedSteps := infiniteVolumeDependencySteps },
   { claim := .adiabaticSetup,
     expectedSteps := [.stateAdiabaticSetup] },
   { claim := .adiabaticCalculation,
     expectedSteps := [.supplyAdiabaticCalculation] },
   { claim := .adiabaticResult,
     expectedSteps := adiabaticInvarianceDependencySteps },
   { claim := .particleSetup, expectedSteps := [.stateParticleSetup] },
   { claim := .minimizationPostulate,
     expectedSteps := [.stateMinimizationPostulate] },
   { claim := .particleCalculation,
     expectedSteps := [.supplyParticleCalculation] },
   { claim := .particleSelection,
     expectedSteps := physicalParticleSelectionDependencySteps },
   { claim := .particleResult,
     expectedSteps := particleDefinitionDependencySteps },
   { claim := .particleContentInterpretation,
     expectedSteps := [.stateParticleContentInterpretation] },
   { claim := .particleContentRelativity,
     expectedSteps := descriptionRelativeParticleContentDependencySteps },
   { claim := .radiationSetup,
     expectedSteps := [.stateRadiationSetup] },
   { claim := .radiationCalculation,
     expectedSteps := [.supplyRadiationCalculation] },
   { claim := .radiationResult,
     expectedSteps := radiationNoCreationDependencySteps },
   { claim := .dustSetup, expectedSteps := [.stateDustSetup] },
   { claim := .dustCalculation,
     expectedSteps := [.supplyDustCalculation] },
   { claim := .dustResult,
     expectedSteps := dustNoCreationDependencySteps },
   { claim := .conformalSetup,
     expectedSteps := [.stateConformalSetup] },
   { claim := .conformalCalculation,
     expectedSteps := [.supplyConformalCalculation] },
   { claim := .conformalBoundedResult,
     expectedSteps := boundedConformalNoCreationDependencySteps },
   { claim := .conformalInterpretation,
     expectedSteps := [.stateConformalInterpretation] },
   { claim := .conformalResult,
     expectedSteps := interpretedConformalNoCreationDependencySteps },
   { claim := .feedbackSetup, expectedSteps := [.stateFeedbackSetup] },
   { claim := .feedbackHypotheses,
     expectedSteps := [.stateFeedbackHypotheses] },
   { claim := .feedbackCalculation,
     expectedSteps := [.supplyFeedbackCalculation] },
   { claim := .feedbackResult,
     expectedSteps := heuristicFeedbackDependencySteps },
   { claim := .presentSetup, expectedSteps := [.statePresentSetup] },
   { claim := .presentApproximation,
     expectedSteps := [.supplyPresentApproximation] },
   { claim := .presentResult,
     expectedSteps := presentUniverseApproximationDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .canonicalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .canonicalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .canonicalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .statisticsSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .statisticsCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .statisticsResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .bogoliubovSetup,
     expectedStatuses := [.definition] },
   { claim := .bogoliubovCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .bogoliubovValueFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .definition] },
   { claim := .bogoliubovInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .bogoliubovResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .infiniteSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .infiniteCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .infiniteResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .adiabaticSetup,
     expectedStatuses := [.definition] },
   { claim := .adiabaticCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .adiabaticResult,
     expectedStatuses := [.paperDerivation, .definition,
       .importedResult] },
   { claim := .particleSetup,
     expectedStatuses := [.definition] },
   { claim := .minimizationPostulate,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .particleCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .particleSelection,
     expectedStatuses := [.interpretiveInference, .definition,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .particleResult,
     expectedStatuses := [.interpretiveInference, .definition,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .particleContentInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .particleContentRelativity,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .radiationSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .radiationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .radiationResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .definition, .physicalPrinciple, .deferredCalculation,
       .controlledApproximation] },
   { claim := .dustSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dustCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .dustResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .definition, .physicalPrinciple, .deferredCalculation,
       .controlledApproximation] },
   { claim := .conformalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .conformalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .conformalBoundedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .conformalInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .conformalResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .feedbackSetup,
     expectedStatuses := [.authorExpectation] },
   { claim := .feedbackHypotheses,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .feedbackCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .feedbackResult,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .interpretiveInference, .definition, .physicalPrinciple,
       .deferredCalculation, .controlledApproximation] },
   { claim := .presentSetup,
     expectedStatuses := [.authorExpectation] },
   { claim := .presentApproximation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .presentResult,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .interpretiveInference, .definition, .physicalPrinciple,
       .deferredCalculation, .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .definition,
       .importedResult, .controlledApproximation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .canonicalQuantization, expectedRoutes := [] },
   { route := .spinStatistics,
     expectedRoutes := [.canonicalQuantization] },
   { route := .bogoliubovCreation,
     expectedRoutes := [.canonicalQuantization] },
   { route := .infiniteVolume,
     expectedRoutes := [.bogoliubovCreation] },
   { route := .adiabaticInvariance, expectedRoutes := [] },
   { route := .physicalParticleDefinition, expectedRoutes := [] },
   { route := .descriptionRelativeParticleContent,
     expectedRoutes := [.bogoliubovCreation, .physicalParticleDefinition] },
   { route := .radiationNoCreation,
     expectedRoutes := [.physicalParticleDefinition] },
   { route := .dustNoCreation,
     expectedRoutes := [.physicalParticleDefinition] },
   { route := .conformalNoCreation, expectedRoutes := [] },
   { route := .heuristicFeedback,
     expectedRoutes := [.radiationNoCreation, .dustNoCreation] },
   { route := .presentUniverseApproximation,
     expectedRoutes := [.dustNoCreation, .conformalNoCreation] },
   { route := .completeScopedResult,
     expectedRoutes := [.canonicalQuantization, .spinStatistics,
       .bogoliubovCreation, .infiniteVolume, .adiabaticInvariance,
       .physicalParticleDefinition, .descriptionRelativeParticleContent,
       .radiationNoCreation, .dustNoCreation, .conformalNoCreation,
       .heuristicFeedback, .presentUniverseApproximation] }]

open ExpandingUniverseFramework.Countermodels

inductive BoundaryId where
  | namedBogoliubovResultNotPrintedOccupationAndDensityFormulas
  | namedBogoliubovRelationNotPrintedOperatorFormulas
  | namedBogoliubovResultNotCoefficientNormalization
  | namedBogoliubovResultNotOccupationIdentity
  | namedBogoliubovResultNotParticleDensityFormula
  | bogoliubovModeExpansionNotParticleProduction
  | adiabaticInvarianceNotExactParticleConservation
  | canonicalQuantizationNotMinimizationPostulate
  | producedParticlesNotSelectedPhysicalParticleDefinition
  | oneNoCreationSpeciesNotUniversalSpeciesNoCreation
  | heuristicCreationFeedbackNotEinsteinFriedmannEquation
  | nonzeroSpinConformalInvarianceNotMinimalScalarInvariance
  | boundedConformalNoCreationNotArbitraryExpansionNoCreation
  | boundedConformalNoCreationNotMinimalScalarNoCreation
  | nonzeroSpinConformalInvarianceNotArbitraryExpansionExtension
deriving DecidableEq, Repr

noncomputable def countermodelMatrix :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .namedBogoliubovResultNotPrintedOccupationAndDensityFormulas =>
      PaperFidelity.Separates
        (hasNamedBogoliubovResult wrongBogoliubovFormulaModel)
        (retainsEquationsTwentyEightFiftyTwoFiftyFive
          wrongBogoliubovFormulaModel)
  | .namedBogoliubovRelationNotPrintedOperatorFormulas =>
      PaperFidelity.Separates
        (hasNamedBogoliubovRelation wrongBogoliubovOperatorFormulaModel)
        (retainsEquationsThirteenThirtyNineForty
          wrongBogoliubovOperatorFormulaModel)
  | .namedBogoliubovResultNotCoefficientNormalization =>
      PaperFidelity.Separates
        (hasNamedBogoliubovResult wrongBogoliubovFormulaModel)
        (wrongBogoliubovFormulaModel.annihilationCoefficientNormSquareValue -
          wrongBogoliubovFormulaModel.creationCoefficientNormSquareValue = 1)
  | .namedBogoliubovResultNotOccupationIdentity =>
      PaperFidelity.Separates
        (hasNamedBogoliubovResult wrongBogoliubovFormulaModel)
        (wrongBogoliubovFormulaModel.modeOccupationValue =
          wrongBogoliubovFormulaModel.creationCoefficientNormSquareValue)
  | .namedBogoliubovResultNotParticleDensityFormula =>
      PaperFidelity.Separates
        (hasNamedBogoliubovResult wrongBogoliubovFormulaModel)
        (wrongBogoliubovFormulaModel.particleDensityValue =
          (2 * Real.pi ^ 2 *
              wrongBogoliubovFormulaModel.scaleFactorValue ^ 3)⁻¹ *
            wrongBogoliubovFormulaModel.radialMomentumIntegralValue)
  | .bogoliubovModeExpansionNotParticleProduction =>
      PaperFidelity.Separates
        (BogoliubovExpansionAt modeExpansionWithoutCreation)
        (PhysicalParticleProductionAt modeExpansionWithoutCreation)
  | .adiabaticInvarianceNotExactParticleConservation =>
      PaperFidelity.Separates
        (AdiabaticInvarianceAt adiabaticWithoutStrictConservation)
        (StrictParticleNumberConservationAt
          adiabaticWithoutStrictConservation)
  | .canonicalQuantizationNotMinimizationPostulate =>
      PaperFidelity.Separates
        (CanonicalQuantizationAt canonicalAndProducedWithoutMinimization)
        (MinimizationSelectedPhysicalParticleAt
          canonicalAndProducedWithoutMinimization)
  | .producedParticlesNotSelectedPhysicalParticleDefinition =>
      PaperFidelity.Separates
        (ProducedParticlesAt canonicalAndProducedWithoutMinimization)
        (MinimizationSelectedPhysicalParticleAt
          canonicalAndProducedWithoutMinimization)
  | .oneNoCreationSpeciesNotUniversalSpeciesNoCreation =>
      PaperFidelity.Separates
        (SelectedSpeciesNoCreationAt oneSpeciesWithoutUniversalNoCreation)
        (EverySelectedSpeciesNoCreationAt oneSpeciesWithoutUniversalNoCreation)
  | .heuristicCreationFeedbackNotEinsteinFriedmannEquation =>
      PaperFidelity.Separates
        (HeuristicCreationFeedbackAt feedbackWithoutEinsteinEquation)
        (EinsteinFriedmannEquationAt feedbackWithoutEinsteinEquation)
  | .nonzeroSpinConformalInvarianceNotMinimalScalarInvariance =>
      PaperFidelity.Separates
        (NonzeroSpinConformalInvarianceAt
          boundedConformalWithoutScalarOrArbitraryExtension)
        (MinimallyCoupledScalarConformalInvarianceAt
          boundedConformalWithoutScalarOrArbitraryExtension)
  | .boundedConformalNoCreationNotArbitraryExpansionNoCreation =>
      PaperFidelity.Separates
        (StaticallyBoundedConformalNoCreationAt
          boundedConformalWithoutScalarOrArbitraryExtension)
        (ArbitraryExpansionConformalNoCreationAt
          boundedConformalWithoutScalarOrArbitraryExtension)
  | .boundedConformalNoCreationNotMinimalScalarNoCreation =>
      PaperFidelity.Separates
        (StaticallyBoundedConformalNoCreationAt
          boundedConformalWithoutScalarOrArbitraryExtension)
        (MinimallyCoupledScalarConformalInvarianceAt
          boundedConformalWithoutScalarOrArbitraryExtension)
  | .nonzeroSpinConformalInvarianceNotArbitraryExpansionExtension =>
      PaperFidelity.Separates
        (NonzeroSpinConformalInvarianceAt
          boundedConformalWithoutScalarOrArbitraryExtension)
        (ArbitraryExpansionConformalNoCreationAt
          boundedConformalWithoutScalarOrArbitraryExtension)

set_option maxRecDepth 450000 in
set_option maxHeartbeats 250000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedBogoliubovResultNotPrintedOccupationAndDensityFormulas =>
      exact
        named_bogoliubov_result_does_not_supply_equations_twenty_eight_fifty_two_and_fifty_five
  | namedBogoliubovRelationNotPrintedOperatorFormulas =>
      exact
        named_bogoliubov_relation_does_not_supply_equations_thirteen_thirty_nine_and_forty
  | namedBogoliubovResultNotCoefficientNormalization =>
      refine
        ⟨named_bogoliubov_result_does_not_supply_equations_twenty_eight_fifty_two_and_fifty_five.1,
          ?_⟩
      norm_num [wrongBogoliubovFormulaModel]
  | namedBogoliubovResultNotOccupationIdentity =>
      refine
        ⟨named_bogoliubov_result_does_not_supply_equations_twenty_eight_fifty_two_and_fifty_five.1,
          ?_⟩
      norm_num [wrongBogoliubovFormulaModel]
  | namedBogoliubovResultNotParticleDensityFormula =>
      refine
        ⟨named_bogoliubov_result_does_not_supply_equations_twenty_eight_fifty_two_and_fifty_five.1,
          ?_⟩
      norm_num [wrongBogoliubovFormulaModel]
  | bogoliubovModeExpansionNotParticleProduction =>
      exact a_bogoliubov_expansion_does_not_by_itself_establish_particle_creation
  | adiabaticInvarianceNotExactParticleConservation =>
      exact adiabatic_invariance_does_not_supply_strict_conservation
  | canonicalQuantizationNotMinimizationPostulate =>
      exact canonical_quantization_does_not_derive_the_minimization_postulate
  | producedParticlesNotSelectedPhysicalParticleDefinition =>
      exact produced_particles_do_not_supply_physical_particle_selection
  | oneNoCreationSpeciesNotUniversalSpeciesNoCreation =>
      exact one_no_creation_regime_does_not_generalize_to_every_species
  | heuristicCreationFeedbackNotEinsteinFriedmannEquation =>
      exact heuristic_feedback_does_not_derive_the_einstein_equation
  | nonzeroSpinConformalInvarianceNotMinimalScalarInvariance =>
      exact nonzero_spin_conformal_invariance_does_not_cover_the_minimal_scalar
  | boundedConformalNoCreationNotArbitraryExpansionNoCreation =>
      exact
        statically_bounded_conformal_no_creation_does_not_supply_arbitrary_expansion_claim
  | boundedConformalNoCreationNotMinimalScalarNoCreation =>
      constructor
      · exact
          statically_bounded_conformal_no_creation_does_not_supply_arbitrary_expansion_claim.1
      · exact
          nonzero_spin_conformal_invariance_does_not_cover_the_minimal_scalar.2
  | nonzeroSpinConformalInvarianceNotArbitraryExpansionExtension =>
      constructor
      · exact
          nonzero_spin_conformal_invariance_does_not_cover_the_minimal_scalar.1
      · exact
          statically_bounded_conformal_no_creation_does_not_supply_arbitrary_expansion_claim.2

theorem fidelity_certificate
    {T : ParkerTypes}
    (context : SemanticContext T)
    (canonical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalQuantization)
    (statistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinStatistics)
    (bogoliubov : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bogoliubovCreation)
    (infinite : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteVolume)
    (adiabatic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticInvariance)
    (particle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalParticleDefinition)
    (relativeContent : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .descriptionRelativeParticleContent)
    (radiation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .radiationNoCreation)
    (dust : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dustNoCreation)
    (conformal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conformalNoCreation)
    (feedback : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heuristicFeedback)
    (present : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .presentUniverseApproximation)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | canonicalQuantization => exact canonical
  | spinStatistics => exact statistics
  | bogoliubovCreation => exact bogoliubov
  | infiniteVolume => exact infinite
  | adiabaticInvariance => exact adiabatic
  | physicalParticleDefinition => exact particle
  | descriptionRelativeParticleContent => exact relativeContent
  | radiationNoCreation => exact radiation
  | dustNoCreation => exact dust
  | conformalNoCreation => exact conformal
  | heuristicFeedback => exact feedback
  | presentUniverseApproximation => exact present
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Parker1969
