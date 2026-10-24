import PhysicsLogic.Papers.SmoluchowskiBrownian1906.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Smoluchowski 1906

Experimental exclusions, finite collision imbalance, distinct small- and
large-particle approximations, diffusion, apparent suspension stability, and
unresolved aggregation remain separate source-grounded propositions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SmoluchowskiBrownian1906

open PhysicsLogic.Logic
open PhysicsLogic.Framework.StochasticDisplacement

namespace Fidelity

def experimentalExclusionDependencySteps : List StepId :=
  [.deriveNamedExclusions, .stateExperimentalRecord, .assessExternalCauses]

def kineticSetupDependencySteps : List StepId :=
  [.stateKineticSetup] ++ experimentalExclusionDependencySteps ++
    [.stateKineticConditions]

def predictiveBranchingDependencySteps : List StepId :=
  [.derivePredictiveBranching, .stateBinomialSetup, .supplyBinomialSupport]

def kineticVisibleMotionDependencySteps : List StepId :=
  [.deriveKineticVisibleMotion] ++ kineticSetupDependencySteps ++
    [.supplyRandomExcessCalculation]

def smallParticleSetupDependencySteps : List StepId :=
  [.stateSmallParticleSetup] ++ kineticVisibleMotionDependencySteps ++
    [.stateSmallParticleConditions]

def persistentSpreadDependencySteps : List StepId :=
  [.deriveSmallParticleSpread] ++ smallParticleSetupDependencySteps ++
    [.supplyPersistentPathCalculation]

def smallAngleTruncationGapDependencySteps : List StepId :=
  [.deriveSmallAngleTruncationGap] ++ persistentSpreadDependencySteps

def foundationalControlledApproximationDependencySteps : List StepId :=
  [.deriveFoundationalSmallAngleApproximation] ++
    smallAngleTruncationGapDependencySteps

def largeParticleSetupDependencySteps : List StepId :=
  [.stateLargeParticleSetup] ++ kineticVisibleMotionDependencySteps ++
    [.stateLargeParticleConditions]

def largeParticleSpreadDependencySteps : List StepId :=
  [.deriveLargeParticleSpread] ++ largeParticleSetupDependencySteps ++
    [.supplyRelaxationDragCalculation]

def correctedRelaxationFactorDependencySteps : List StepId :=
  [.deriveCorrectedRelaxationFactor] ++ largeParticleSpreadDependencySteps

def diffusionSetupDependencySteps : List StepId :=
  [.stateDiffusionSetup] ++ persistentSpreadDependencySteps ++
    [.stateSpreadBridge, .stateDiffusionConditions]

def diffusionResultDependencySteps : List StepId :=
  [.deriveDiffusion] ++ diffusionSetupDependencySteps ++
    [.supplyDiffusionCalculation]

def suspensionSetupDependencySteps : List StepId :=
  [.stateSuspensionSetup] ++ diffusionResultDependencySteps ++
    [.stateSuspensionBridge, .stateSuspensionConditions]

def suspensionStabilityDependencySteps : List StepId :=
  [.deriveStabilityResult] ++ suspensionSetupDependencySteps ++
    [.supplySuspensionCalculation]

def qualifiedConclusionDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .deriveNamedExclusions,
    .stateExperimentalRecord, .assessExternalCauses,
    .deriveKineticVisibleMotion, .stateKineticSetup,
    .stateKineticConditions, .supplyRandomExcessCalculation,
    .deriveSmallParticleSpread, .stateSmallParticleSetup,
    .stateSmallParticleConditions, .supplyPersistentPathCalculation,
    .deriveLargeParticleSpread, .stateLargeParticleSetup,
    .stateLargeParticleConditions, .supplyRelaxationDragCalculation,
    .deriveDiffusion, .stateDiffusionSetup, .stateSpreadBridge,
    .stateDiffusionConditions, .supplyDiffusionCalculation,
    .deriveStabilityResult, .stateSuspensionSetup,
    .stateSuspensionBridge, .stateSuspensionConditions,
    .supplySuspensionCalculation, .derivePredictiveBranching,
    .stateBinomialSetup, .supplyBinomialSupport, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .experimentalRecord,
     expectedSteps := [.stateExperimentalRecord] },
   { claim := .causeAssessment, expectedSteps := [.assessExternalCauses] },
   { claim := .exclusionResult,
     expectedSteps := experimentalExclusionDependencySteps },
   { claim := .kineticConditions,
     expectedSteps := [.stateKineticConditions] },
   { claim := .kineticSetup, expectedSteps := kineticSetupDependencySteps },
   { claim := .binomialSetup, expectedSteps := [.stateBinomialSetup] },
   { claim := .binomialCalculation,
     expectedSteps := [.supplyBinomialSupport] },
   { claim := .predictiveBranching,
     expectedSteps := predictiveBranchingDependencySteps },
   { claim := .kineticCalculation,
     expectedSteps := [.supplyRandomExcessCalculation] },
   { claim := .kineticResult,
     expectedSteps := kineticVisibleMotionDependencySteps },
   { claim := .smallConditions,
     expectedSteps := [.stateSmallParticleConditions] },
   { claim := .smallSetup,
     expectedSteps := smallParticleSetupDependencySteps },
   { claim := .persistentCalculation,
     expectedSteps := [.supplyPersistentPathCalculation] },
   { claim := .smallSpread,
     expectedSteps := persistentSpreadDependencySteps },
   { claim := .smallAngleTruncationGap,
     expectedSteps := smallAngleTruncationGapDependencySteps },
   { claim := .foundationalApproximation,
     expectedSteps := foundationalControlledApproximationDependencySteps },
   { claim := .largeConditions,
     expectedSteps := [.stateLargeParticleConditions] },
   { claim := .largeSetup,
     expectedSteps := largeParticleSetupDependencySteps },
   { claim := .dragCalculation,
     expectedSteps := [.supplyRelaxationDragCalculation] },
   { claim := .largeSpread,
     expectedSteps := largeParticleSpreadDependencySteps },
   { claim := .correctedRelaxationFactor,
     expectedSteps := correctedRelaxationFactorDependencySteps },
   { claim := .spreadBridge, expectedSteps := [.stateSpreadBridge] },
   { claim := .diffusionConditions,
     expectedSteps := [.stateDiffusionConditions] },
   { claim := .diffusionSetup,
     expectedSteps := diffusionSetupDependencySteps },
   { claim := .diffusionCalculation,
     expectedSteps := [.supplyDiffusionCalculation] },
   { claim := .diffusionResult,
     expectedSteps := diffusionResultDependencySteps },
   { claim := .suspensionBridge,
     expectedSteps := [.stateSuspensionBridge] },
   { claim := .suspensionConditions,
     expectedSteps := [.stateSuspensionConditions] },
   { claim := .suspensionSetup,
     expectedSteps := suspensionSetupDependencySteps },
   { claim := .suspensionCalculation,
     expectedSteps := [.supplySuspensionCalculation] },
   { claim := .stabilityResult,
     expectedSteps := suspensionStabilityDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .qualifiedConclusion,
     expectedSteps := qualifiedConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .experimentalRecord,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .causeAssessment, expectedStatuses := [.paperDerivation] },
   { claim := .exclusionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .kineticConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .kineticSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation] },
   { claim := .binomialSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .binomialCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .predictiveBranching,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .kineticCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .kineticResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .smallConditions,
     expectedStatuses := [.controlledApproximation] },
   { claim := .smallSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .persistentCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .smallSpread,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .smallAngleTruncationGap,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .foundationalApproximation,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .largeConditions,
     expectedStatuses := [.controlledApproximation] },
   { claim := .largeSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .dragCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .largeSpread,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .correctedRelaxationFactor,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .spreadBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .diffusionConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .diffusionSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation,
       .controlledApproximation, .deferredCalculation,
       .interpretiveInference] },
   { claim := .diffusionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .diffusionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation, .deferredCalculation,
       .interpretiveInference] },
   { claim := .suspensionBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .suspensionConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .suspensionSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation,
       .controlledApproximation, .deferredCalculation,
       .interpretiveInference] },
   { claim := .suspensionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .stabilityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation, .deferredCalculation,
       .interpretiveInference] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedConclusion,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .controlledApproximation,
       .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .experimentalExclusions, expectedRoutes := [] },
   { route := .kineticImpulses,
     expectedRoutes := [.experimentalExclusions] },
   { route := .probabilityBranching, expectedRoutes := [] },
   { route := .smallParticlePersistence,
     expectedRoutes := [.kineticImpulses] },
   { route := .largeParticleDrag,
     expectedRoutes := [.kineticImpulses] },
   { route := .diffusion,
     expectedRoutes := [.smallParticlePersistence] },
   { route := .suspensionStability,
     expectedRoutes := [.diffusion] },
   { route := .scope,
     expectedRoutes := [.experimentalExclusions, .kineticImpulses,
       .probabilityBranching, .smallParticlePersistence,
       .largeParticleDrag, .diffusion, .suspensionStability] }]

open BrownianFramework.Countermodels

inductive BoundaryId where
  | rawDisplacementNotCentralDispersion
  | independentCollisionPlanesNotZeroCrossMoments
  | coarseCountGateNotExactFiniteFormula
  | largeCountNotUnitRelativeAsymptotics
  | namedPersistentSpreadNotOriginalFlightFormulas
  | namedPersistentSpreadNotOriginalDisplacementCoefficient
  | namedPersistentSpreadNotManyFlightSegments
  | controlledSmallAngleNotExactQuadraticCosine
  | namedRelaxationSpreadNotOriginalStokesFormulas
  | namedRelaxationSpreadNotStokesResistance
  | correctedRelaxationNotPreliminaryDisplacement
  | balancedCollisionDirectionsNotExactCancellation
  | balancedCollisionDirectionsNotEqualRealizedCollisionCounts
  | squareRootSpreadNotDiffusionTransportEquation
  | approximateCoefficientAgreementNotExactIdentity
  | slowSettlingNotResolvedAggregation
  | slowSettlingNotObservedAggregation
deriving DecidableEq, Repr

noncomputable def countermodelMatrix :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .rawDisplacementNotCentralDispersion =>
      PaperFidelity.Separates
        (observationAt (PersistentFlight.process 1 (Real.pi / 3)) 1).NonvacuousSpreadingAt
        (observationAt (PersistentFlight.process 1 (Real.pi / 3)) 1).PositiveDispersionAt
  | .independentCollisionPlanesNotZeroCrossMoments =>
      PaperFidelity.Separates
        (ProbabilityTheory.iIndepFun
          (fun step (history : PersistentFlight.AzimuthHistory) => history step) PersistentFlight.historyLaw /\
          ProbabilityMomentDataAt (PersistentFlight.process 1 (Real.pi / 3)) 2)
        (stepCrossMoment (PersistentFlight.process 1 (Real.pi / 3)) 0 1 = 0)
  | .coarseCountGateNotExactFiniteFormula =>
      PaperFidelity.Separates
        (ProbabilityMomentDataAt (PersistentFlight.process 1 (Real.pi / 3)) 4 /\
          1 < (3 : Real) * (1 - Real.cos (Real.pi / 3)) /\
          0 < Real.cos (Real.pi / 3) /\ Real.cos (Real.pi / 3) < 1)
        (PersistentFlight.finitePathFactor (Real.cos (Real.pi / 3)) 3 =
          2 * (3 : Real) / (1 - Real.cos (Real.pi / 3)))
  | .largeCountNotUnitRelativeAsymptotics =>
      PaperFidelity.Separates
        (Filter.Tendsto (fun n : Nat => PersistentFlight.finitePathFactor (1 / 2) n /
          (2 * (n : Real) / (1 - 1 / 2))) Filter.atTop (nhds (3 / 4 : Real)))
        (Filter.Tendsto (fun n : Nat => PersistentFlight.finitePathFactor (1 / 2) n /
          (2 * (n : Real) / (1 - 1 / 2))) Filter.atTop (nhds (1 : Real)))
  | .namedPersistentSpreadNotOriginalFlightFormulas =>
      PaperFidelity.Separates
        (namedPersistentFlightSpreadAvailable
          persistentSpreadWithoutOriginalFormula)
        (originalPersistentFlightFormulas
          persistentSpreadWithoutOriginalFormula)
  | .namedPersistentSpreadNotOriginalDisplacementCoefficient =>
      PaperFidelity.Separates
        (namedPersistentFlightSpreadAvailable
          persistentSpreadWithoutOriginalFormula)
        (persistentSpreadWithoutOriginalFormula.rmsDisplacement =
          8 / 3 * persistentSpreadWithoutOriginalFormula.molecularSpeed /
            Real.sqrt persistentSpreadWithoutOriginalFormula.collisionRate)
  | .namedPersistentSpreadNotManyFlightSegments =>
      PaperFidelity.Separates
        (namedPersistentFlightSpreadAvailable
          persistentSpreadWithoutOriginalFormula)
        (1 < persistentSpreadWithoutOriginalFormula.segmentCount)
  | .controlledSmallAngleNotExactQuadraticCosine =>
      PaperFidelity.Separates
        (controlledSmallAngleApproximationAt
          piThirdControlledSmallAngleApproximation)
        (exactQuadraticCosineIdentityAt
          piThirdControlledSmallAngleApproximation)
  | .namedRelaxationSpreadNotOriginalStokesFormulas =>
      PaperFidelity.Separates
        (namedRelaxationStokesSpreadAvailable
          relaxationSpreadWithoutStokesFormula)
        (originalRelaxationStokesFormulas
          relaxationSpreadWithoutStokesFormula)
  | .namedRelaxationSpreadNotStokesResistance =>
      PaperFidelity.Separates
        (namedRelaxationStokesSpreadAvailable
          relaxationSpreadWithoutStokesFormula)
        (relaxationSpreadWithoutStokesFormula.resistance =
          6 * Real.pi * relaxationSpreadWithoutStokesFormula.viscosity *
            relaxationSpreadWithoutStokesFormula.particleRadius)
  | .correctedRelaxationNotPreliminaryDisplacement =>
      PaperFidelity.Separates
        (originalRelaxationApproximationStagesAt
          positiveDistinctRelaxationApproximationStages)
        (approximationStagesCoincideAt
          positiveDistinctRelaxationApproximationStages)
  | .balancedCollisionDirectionsNotExactCancellation =>
      PaperFidelity.Separates
        (balancedCollisionDirections balancedDirectionsWithFiniteExcess)
        (exactCollisionCancellation balancedDirectionsWithFiniteExcess)
  | .balancedCollisionDirectionsNotEqualRealizedCollisionCounts =>
      PaperFidelity.Separates
        (balancedCollisionDirections balancedDirectionsWithFiniteExcess)
        (balancedDirectionsWithFiniteExcess.positiveCollisionCount =
          balancedDirectionsWithFiniteExcess.negativeCollisionCount)
  | .squareRootSpreadNotDiffusionTransportEquation =>
      PaperFidelity.Separates
        (squareRootSpreadAvailable spreadWithoutDiffusionBridge)
        (diffusionTransportBridge spreadWithoutDiffusionBridge)
  | .approximateCoefficientAgreementNotExactIdentity =>
      PaperFidelity.Separates
        (nearCoefficientAgreement nearButDistinctBrownianCoefficients)
        (exactCoefficientAgreement nearButDistinctBrownianCoefficients)
  | .slowSettlingNotResolvedAggregation =>
      PaperFidelity.Separates
        (apparentStabilityFromSlowSettling
          slowSettlingWithoutAggregationResolution)
        (aggregationMechanismResolved
          slowSettlingWithoutAggregationResolution)
  | .slowSettlingNotObservedAggregation =>
      PaperFidelity.Separates
        (apparentStabilityFromSlowSettling
          slowSettlingWithoutAggregationResolution)
        (0 < slowSettlingWithoutAggregationResolution.aggregationObservationCount)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | rawDisplacementNotCentralDispersion =>
      exact PersistentFlight.Countermodels.positive_raw_displacement_does_not_supply_statistical_dispersion
  | independentCollisionPlanesNotZeroCrossMoments =>
      exact PersistentFlight.Countermodels.independent_collision_azimuths_do_not_erase_raw_cross_moments
  | coarseCountGateNotExactFiniteFormula =>
      exact PersistentFlight.Countermodels.coarse_many_collision_gate_does_not_make_finite_factor_exactly_leading
  | largeCountNotUnitRelativeAsymptotics =>
      exact PersistentFlight.Countermodels.increasing_count_alone_does_not_give_unit_relative_asymptotics
  | namedPersistentSpreadNotOriginalFlightFormulas =>
      exact named_persistent_flight_spread_does_not_supply_original_formulas
  | namedPersistentSpreadNotOriginalDisplacementCoefficient =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        namedPersistentFlightSpreadAvailable,
        persistentSpreadWithoutOriginalFormula]
  | namedPersistentSpreadNotManyFlightSegments =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        namedPersistentFlightSpreadAvailable,
        persistentSpreadWithoutOriginalFormula]
  | controlledSmallAngleNotExactQuadraticCosine =>
      exact
        controlled_small_angle_approximation_does_not_make_truncation_exact
  | namedRelaxationSpreadNotOriginalStokesFormulas =>
      exact named_relaxation_stokes_spread_does_not_supply_original_formulas
  | namedRelaxationSpreadNotStokesResistance =>
      refine ⟨named_relaxation_stokes_spread_does_not_supply_original_formulas.1,
        ?_⟩
      intro stokes
      norm_num [relaxationSpreadWithoutStokesFormula] at stokes
      nlinarith [Real.pi_gt_three]
  | correctedRelaxationNotPreliminaryDisplacement =>
      exact
        original_relaxation_stages_do_not_identify_preliminary_and_corrected_spread
  | balancedCollisionDirectionsNotExactCancellation =>
      exact balanced_collision_directions_do_not_imply_exact_cancellation
  | balancedCollisionDirectionsNotEqualRealizedCollisionCounts =>
      refine ⟨balanced_collision_directions_do_not_imply_exact_cancellation.1,
        ?_⟩
      norm_num [balancedDirectionsWithFiniteExcess]
  | squareRootSpreadNotDiffusionTransportEquation =>
      exact square_root_spread_does_not_supply_diffusion_bridge
  | approximateCoefficientAgreementNotExactIdentity =>
      exact near_coefficient_agreement_does_not_imply_exact_agreement
  | slowSettlingNotResolvedAggregation =>
      exact slow_settling_does_not_resolve_aggregation
  | slowSettlingNotObservedAggregation =>
      refine ⟨slow_settling_does_not_resolve_aggregation.1, ?_⟩
      norm_num [slowSettlingWithoutAggregationResolution]

theorem fidelity_certificate
    {T : BrownianTypes}
    (context : SemanticContext T)
    (experimental : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalExclusions)
    (kinetic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kineticImpulses)
    (probability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilityBranching)
    (smallParticle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallParticlePersistence)
    (largeParticle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeParticleDrag)
    (diffusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .diffusion)
    (stability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .suspensionStability)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | experimentalExclusions => exact experimental
  | kineticImpulses => exact kinetic
  | probabilityBranching => exact probability
  | smallParticlePersistence => exact smallParticle
  | largeParticleDrag => exact largeParticle
  | diffusion => exact diffusion
  | suspensionStability => exact stability
  | scope => exact scope

end Fidelity

namespace SemanticContext

theorem certified_persistent_route_retains_actual_finite_path_moments
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .smallParticlePersistence) :
    context.framework.ActualFiniteFlightResultAt := by
  have result : context.interpretAtom .smallParticleSpreadResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .smallParticlePersistence .smallSpread (.atom .smallParticleSpreadResult) certificate
      (by change ClaimId.smallSpread ∈ smallRoute.outputs; decide) (by rfl)
  exact result.2.2.2.2.2.2.2

end SemanticContext

end PhysicsLogic.Papers.SmoluchowskiBrownian1906
