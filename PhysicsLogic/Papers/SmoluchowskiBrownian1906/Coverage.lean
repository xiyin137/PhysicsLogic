import PhysicsLogic.Papers.SmoluchowskiBrownian1906
import PhysicsLogic.Papers.SmoluchowskiBrownian1906.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Smoluchowski 1906 Brownian Motion

Every source-map atom has paper-local proposition-valued semantics, and every
route has a checked realization theorem. Earlier certified outputs are used to
construct later paper-local setups.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SmoluchowskiBrownian1906

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BrownianTypes) where
  framework : BrownianFramework T

namespace SemanticContext

variable {T : BrownianTypes}

def ExperimentalExclusionResult (context : SemanticContext T) : Prop :=
  context.framework.convectionExplanationExcluded
      context.framework.selectedObservation
        context.framework.experimentalRegime ∧
    context.framework.illuminationExplanationExcluded
      context.framework.selectedObservation
        context.framework.experimentalRegime ∧
    context.framework.capillaryExplanationExcluded
      context.framework.selectedObservation
        context.framework.experimentalRegime ∧
    ¬context.framework.externalCauseSurveyExhaustive
      context.framework.selectedObservation
        context.framework.experimentalRegime

def KineticVisibleMotionResult (context : SemanticContext T) : Prop :=
  context.framework.finiteCollisionExcessScalesAsSquareRoot
      context.framework.molecularCollision context.framework.observationInterval
        context.framework.kineticRegime ∧
    ¬context.framework.collisionImpulsesCancelExactly
      context.framework.molecularCollision context.framework.observationInterval
        context.framework.kineticRegime ∧
    context.framework.randomExcessProducesMacroscopicVelocityChange
      context.framework.molecularCollision context.framework.selectedParticle
        context.framework.observationInterval context.framework.kineticRegime ∧
    context.framework.equipartitionSetsStationaryEnergy
      context.framework.selectedParticle context.framework.selectedMedium
        context.framework.stationaryKineticEnergy
          context.framework.kineticRegime ∧
    context.framework.stationaryEnergyBoundsVelocityGrowth
      context.framework.stationaryKineticEnergy
        context.framework.microscopicVelocity context.framework.kineticRegime ∧
    context.framework.microscopicDirectionChangesRapidly
      context.framework.selectedParticle context.framework.microscopicVelocity
        context.framework.kineticRegime ∧
    context.framework.microscopeTracksAveragedPosition
      context.framework.selectedObservation context.framework.selectedParticle
        context.framework.observationInterval context.framework.kineticRegime ∧
    context.framework.visibleMotionIsProjectionOfSpatialMotion
      context.framework.selectedObservation context.framework.zigzagPath
        context.framework.kineticRegime ∧
    ¬context.framework.visibleVelocityEqualsMicroscopicVelocity
      context.framework.visibleVelocity context.framework.microscopicVelocity
        context.framework.kineticRegime

def SmallParticleSpreadResult (context : SemanticContext T) : Prop :=
  context.framework.angularAveragingCalculationSupplied
      context.framework.zigzagPath context.framework.molecularCollision
        context.framework.smallParticleRegime ∧
    context.framework.manyCollisionLimitApplicable
      context.framework.zigzagPath context.framework.smallParticleRegime ∧
    context.framework.meanSquareDisplacementLinear
      context.framework.zigzagPath context.framework.observationInterval
        context.framework.smallParticleRegime ∧
    context.framework.rmsDisplacementSquareRootLaw
      context.framework.rmsDisplacement context.framework.observationInterval
        context.framework.smallParticleRegime ∧
    context.framework.displacementIndependentOfParticleMass
      context.framework.rmsDisplacement context.framework.selectedParticle
        context.framework.smallParticleRegime ∧
    ¬context.framework.persistentPathFormulaExactMicroscopicDynamics
      context.framework.zigzagPath context.framework.smallParticleRegime ∧
    context.framework.OriginalPersistentFlightFormulaPackageAt ∧
      context.framework.ActualFiniteFlightResultAt

def LargeParticleSpreadResult (context : SemanticContext T) : Prop :=
  context.framework.relaxationLawCalculated
      context.framework.selectedParticle context.framework.stokesResistance
        context.framework.relaxationTime
          context.framework.largeParticleRegime ∧
    context.framework.relaxationTimeDefinesEffectiveStraightSegment
      context.framework.relaxationTime context.framework.zigzagPath
        context.framework.largeParticleRegime ∧
    context.framework.randomFlightReplacementApplicable
      context.framework.zigzagPath context.framework.largeParticleRegime ∧
    context.framework.stokesResistanceApplicable
      context.framework.selectedParticle context.framework.selectedMedium
        context.framework.stokesResistance
          context.framework.largeParticleRegime ∧
    context.framework.largeParticleSpreadCalculated
      context.framework.rmsDisplacement context.framework.stokesResistance
        context.framework.observationInterval
          context.framework.largeParticleRegime ∧
    context.framework.meanSquareDisplacementLinear
      context.framework.zigzagPath context.framework.observationInterval
        context.framework.largeParticleRegime ∧
    context.framework.rmsDisplacementSquareRootLaw
      context.framework.rmsDisplacement context.framework.observationInterval
        context.framework.largeParticleRegime ∧
    context.framework.nearAgreementWithEinsteinCoefficient
      context.framework.rmsDisplacement
        context.framework.largeParticleRegime ∧
    context.framework.numericalFactorDiffersFromEinstein
      context.framework.rmsDisplacement
        context.framework.largeParticleRegime ∧
    ¬context.framework.exactCoefficientAgreementWithEinstein
      context.framework.rmsDisplacement
        context.framework.largeParticleRegime ∧
    context.framework.OriginalRelaxationStokesFormulaPackageAt

def DiffusionResult (context : SemanticContext T) : Prop :=
  context.framework.stochasticSpreadImpliesDiffusiveTransport
      context.framework.rmsDisplacement context.framework.selectedSystem
        context.framework.diffusionRegime ∧
    context.framework.diffusionCoefficientCalculated
      context.framework.selectedDiffusionCoefficient
        context.framework.rmsDisplacement
          context.framework.diffusionRegime ∧
    context.framework.suspendedParticlesDiffuseThroughMedium
      context.framework.selectedSystem
        context.framework.selectedDiffusionCoefficient
          context.framework.diffusionRegime ∧
    context.framework.observedEmulsionDiffusionSupportsPrediction
      context.framework.selectedObservation context.framework.selectedSystem
        context.framework.diffusionRegime ∧
    context.framework.osmoticConsequencesExpected
      context.framework.selectedSystem context.framework.diffusionRegime

def StabilityResult (context : SemanticContext T) : Prop :=
  context.framework.stationaryGravitationalProfileCalculated
      context.framework.gravitationalProfile
        context.framework.selectedDiffusionCoefficient
          context.framework.suspensionRegime ∧
    ¬context.framework.realStabilitySignificantForVisibleParticles
      context.framework.gravitationalProfile
        context.framework.suspensionRegime ∧
    context.framework.viscousSettlingCanBeObservationallyHidden
      context.framework.selectedParticle context.framework.selectedMedium
        context.framework.suspensionRegime ∧
    context.framework.apparentStabilityExplainedBySlowSettling
      context.framework.selectedSystem context.framework.suspensionRegime ∧
    ¬context.framework.aggregationMechanismResolved
      context.framework.selectedSystem context.framework.suspensionRegime ∧
    ¬context.framework.stabilityMechanismsExhaustAllObservations
      context.framework.selectedSystem context.framework.suspensionRegime

def QualifiedConclusion (context : SemanticContext T) : Prop :=
  context.ExperimentalExclusionResult ∧
    context.KineticVisibleMotionResult ∧
    context.SmallParticleSpreadResult ∧
    context.LargeParticleSpreadResult ∧
    context.DiffusionResult ∧
    context.StabilityResult ∧
    context.framework.PredictiveCollisionExcessBranching ∧
    (¬context.framework.directExperimentalVerificationCompleted
        context.framework.selectedObservation ∧
      context.framework.agreementStronglySupportsKineticInterpretation
        context.framework.selectedObservation
          context.framework.kineticDescription
            context.framework.experimentalRegime ∧
      ¬context.framework.approximationValidForLiquidsWithoutQualification
        context.framework.largeParticleRegime ∧
      ¬context.framework.exactCoefficientAgreementWithEinstein
        context.framework.rmsDisplacement
          context.framework.largeParticleRegime ∧
      ¬context.framework.aggregationMechanismResolved
        context.framework.selectedSystem context.framework.suspensionRegime)

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .experimentalRecord =>
      context.framework.ExperimentalRecord
  | .externalCauseAssessment =>
      context.framework.ExternalCauseAssessment
  | .namedMacroscopicCausesExcluded =>
      context.ExperimentalExclusionResult
  | .kineticImpulseConditions =>
      context.framework.KineticImpulseConditions
  | .kineticImpulseSetup =>
      context.framework.KineticImpulseSetup
  | .binomialExcessBranchingSetup =>
      context.framework.BinomialExcessBranchingSetup
  | .binomialPositiveSupportCalculation =>
      context.framework.BinomialPositiveSupportCalculation
  | .predictiveCollisionExcessBranching =>
      context.framework.PredictiveCollisionExcessBranching
  | .randomExcessEquipartitionCalculation =>
      context.framework.RandomExcessAndEquipartitionCalculation
  | .kineticVisibleMotionResult =>
      context.KineticVisibleMotionResult
  | .smallParticleConditions =>
      context.framework.SmallParticleConditions
  | .smallParticleSetup =>
      context.framework.SmallParticleSetup
  | .persistentPathCalculation =>
      context.framework.PersistentPathCalculation
  | .smallParticleSpreadResult =>
      context.SmallParticleSpreadResult
  | .controlledSmallAngleTruncationGap =>
      context.framework.ControlledSmallAngleTruncationGapAt
  | .foundationalControlledSmallAngleApproximation =>
      context.framework.ControlledPersistentDeflectionApproximationAt
  | .largeParticleConditions =>
      context.framework.LargeParticleConditions
  | .largeParticleSetup =>
      context.framework.LargeParticleSetup
  | .relaxationDragCalculation =>
      context.framework.RelaxationDragCalculation
  | .largeParticleSpreadResult =>
      context.LargeParticleSpreadResult
  | .correctedRelaxationApproximation =>
      context.framework.CorrectedRelaxationApproximationAt
  | .spreadRegimeBridge =>
      context.framework.SpreadRegimeBridge
  | .diffusionConditions =>
      context.framework.DiffusionConditions
  | .diffusionSetup =>
      context.framework.DiffusionSetup
  | .diffusionCalculation =>
      context.framework.DiffusionCalculation
  | .diffusionResult =>
      context.DiffusionResult
  | .diffusionToSuspensionBridge =>
      context.framework.DiffusionToSuspensionBridge
  | .suspensionConditions =>
      context.framework.SuspensionConditions
  | .suspensionSetup =>
      context.framework.SuspensionSetup
  | .suspensionCalculation =>
      context.framework.SuspensionCalculation
  | .stabilityResult =>
      context.StabilityResult
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedConclusion =>
      context.QualifiedConclusion

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusionId
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem experimental_exclusions_route_is_semantically_realized
    (context : SemanticContext T)
    (record : context.framework.ExperimentalRecord)
    (assessment : context.framework.ExternalCauseAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalExclusions := by
  have recordClaim :=
    atomClaim context .experimentalRecord .experimentalRecord
      (by rfl) record
  have assessmentClaim :=
    atomClaim context .causeAssessment .externalCauseAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom experimentalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExperimentalRecord, .assessExternalCauses,
        .deriveNamedExclusions]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExperimentalRecord
        .experimentalRecord (by decide) recordClaim
    · exact certifyPremiseFreeStep context .assessExternalCauses
        .causeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveNamedExclusions
        [.experimentalRecord, .causeAssessment] .exclusionResult
          (by decide)
      intro premises
      have recordFromPremises :=
        atomOfPremise context
          [.experimentalRecord, .causeAssessment] premises
            .experimentalRecord .experimentalRecord
              (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.experimentalRecord, .causeAssessment] premises
            .causeAssessment .externalCauseAssessment
              (by simp) (by rfl)
      exact atomClaim context .exclusionResult
        .namedMacroscopicCausesExcluded (by rfl)
          (context.framework
            |>.experimental_generality_and_controls_exclude_named_macroscopic_causes
              recordFromPremises assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds experimentalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .experimentalExclusions experimentalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem kinetic_impulses_route_is_semantically_realized
    (context : SemanticContext T)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalExclusions)
    (conditions : context.framework.KineticImpulseConditions)
    (calculation :
      context.framework.RandomExcessAndEquipartitionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kineticImpulses := by
  have conditionsClaim :=
    atomClaim context .kineticConditions .kineticImpulseConditions
      (by rfl) conditions
  have calculationClaim :=
    atomClaim context .kineticCalculation
      .randomExcessEquipartitionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom kineticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKineticConditions, .stateKineticSetup,
        .supplyRandomExcessCalculation,
        .deriveKineticVisibleMotion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateKineticConditions
        .kineticConditions (by decide) conditionsClaim
    · apply certifyPremiseAwareStep context .stateKineticSetup
        [.exclusionResult, .kineticConditions] .kineticSetup
          (by decide)
      intro premises
      have exclusionsFromPremises :=
        atomOfPremise context [.exclusionResult, .kineticConditions] premises
          .exclusionResult .namedMacroscopicCausesExcluded
            (by simp) (by rfl)
      have conditionsFromPremises :=
        atomOfPremise context [.exclusionResult, .kineticConditions]
          premises .kineticConditions .kineticImpulseConditions
            (by simp) (by rfl)
      rcases conditionsFromPremises with
        ⟨valid, impacts, smallImpulse, balanced⟩
      exact atomClaim context .kineticSetup .kineticImpulseSetup
        (by rfl)
          ⟨exclusionsFromPremises.1, exclusionsFromPremises.2.1,
            exclusionsFromPremises.2.2.1, valid, impacts,
            smallImpulse, balanced⟩
    · exact certifyPremiseFreeStep context .supplyRandomExcessCalculation
        .kineticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveKineticVisibleMotion
        [.kineticSetup, .kineticCalculation] .kineticResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.kineticSetup, .kineticCalculation]
          premises .kineticSetup .kineticImpulseSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.kineticSetup, .kineticCalculation]
          premises .kineticCalculation .randomExcessEquipartitionCalculation
            (by simp) (by rfl)
      exact atomClaim context .kineticResult
        .kineticVisibleMotionResult (by rfl)
          (context.framework
            |>.finite_collision_imbalance_and_equipartition_explain_visible_motion
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kineticRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.experimentalExclusions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact experimentalCertificate
  exact
    certifyRoute context .kineticImpulses kineticRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem probability_branching_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.BinomialExcessBranchingSetup)
    (calculation : context.framework.BinomialPositiveSupportCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilityBranching := by
  have setupClaim :=
    atomClaim context .binomialSetup .binomialExcessBranchingSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .binomialCalculation
      .binomialPositiveSupportCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom probabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBinomialSetup, .supplyBinomialSupport,
        .derivePredictiveBranching]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBinomialSetup
        .binomialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBinomialSupport
        .binomialCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePredictiveBranching
        [.binomialSetup, .binomialCalculation]
          .predictiveBranching (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.binomialSetup, .binomialCalculation]
          premises .binomialSetup .binomialExcessBranchingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.binomialSetup, .binomialCalculation]
          premises .binomialCalculation .binomialPositiveSupportCalculation
            (by simp) (by rfl)
      exact atomClaim context .predictiveBranching
        .predictiveCollisionExcessBranching (by rfl)
          (context.framework
            |>.equiprobable_binomial_excess_realizes_predictive_branching
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds probabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .probabilityBranching probabilityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem small_particle_route_is_semantically_realized
    (context : SemanticContext T)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalExclusions)
    (kineticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .kineticImpulses)
    (conditions : context.framework.SmallParticleConditions)
    (calculation : context.framework.PersistentPathCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallParticlePersistence := by
  have conditionsClaim :=
    atomClaim context .smallConditions .smallParticleConditions
      (by rfl) conditions
  have calculationClaim :=
    atomClaim context .persistentCalculation .persistentPathCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom smallRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSmallParticleConditions, .stateSmallParticleSetup,
        .supplyPersistentPathCalculation,
        .deriveSmallParticleSpread, .deriveSmallAngleTruncationGap,
        .deriveFoundationalSmallAngleApproximation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSmallParticleConditions
        .smallConditions (by decide) conditionsClaim
    · apply certifyPremiseAwareStep context .stateSmallParticleSetup
        [.kineticResult, .smallConditions] .smallSetup
          (by decide)
      intro premises
      have kineticFromPremises :=
        atomOfPremise context [.kineticResult, .smallConditions] premises
          .kineticResult .kineticVisibleMotionResult
            (by simp) (by rfl)
      have conditionsFromPremises :=
        atomOfPremise context [.kineticResult, .smallConditions]
          premises .smallConditions .smallParticleConditions
            (by simp) (by rfl)
      rcases conditionsFromPremises with
        ⟨valid, smallParticle, negligibleResponse, independent,
          isotropic, constantSpeed, persistent, equalSegments⟩
      exact atomClaim context .smallSetup .smallParticleSetup
        (by rfl)
          ⟨valid, kineticFromPremises.2.2.2.1, smallParticle,
            negligibleResponse, independent, isotropic, constantSpeed,
            persistent, equalSegments⟩
    · exact certifyPremiseFreeStep context
        .supplyPersistentPathCalculation .persistentCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSmallParticleSpread
        [.smallSetup, .persistentCalculation] .smallSpread
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.smallSetup, .persistentCalculation]
          premises .smallSetup .smallParticleSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.smallSetup, .persistentCalculation]
          premises .persistentCalculation .persistentPathCalculation
            (by simp) (by rfl)
      exact atomClaim context .smallSpread .smallParticleSpreadResult
        (by rfl)
          (context.framework
            |>.persistent_direction_model_gives_large_step_square_root_spread
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveSmallAngleTruncationGap
        [.smallSpread] .smallAngleTruncationGap (by decide)
      intro premises
      have spreadFromPremises := atomOfPremise context
        [.smallSpread] premises .smallSpread .smallParticleSpreadResult
          (by simp) (by rfl)
      exact atomClaim context .smallAngleTruncationGap
        .controlledSmallAngleTruncationGap (by rfl)
        (context.framework
          |>.original_persistent_flight_derives_strict_small_angle_truncation_gap
            spreadFromPremises.2.2.2.2.2.2.1)
    · apply certifyPremiseAwareStep context
        .deriveFoundationalSmallAngleApproximation
          [.smallAngleTruncationGap, .smallSetup]
            .foundationalApproximation (by decide)
      intro premises
      have gapFromPremises := atomOfPremise context
        [.smallAngleTruncationGap, .smallSetup] premises
          .smallAngleTruncationGap .controlledSmallAngleTruncationGap
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.smallAngleTruncationGap, .smallSetup] premises
          .smallSetup .smallParticleSetup (by simp) (by rfl)
      exact atomClaim context .foundationalApproximation
        .foundationalControlledSmallAngleApproximation (by rfl)
        (context.framework
          |>.small_angle_gap_realizes_foundational_controlled_approximation
            setupFromPremises gapFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds smallRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.kineticImpulses, .experimentalExclusions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact kineticCertificate
    · exact experimentalCertificate
  exact
    certifyRoute context .smallParticlePersistence smallRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem large_particle_route_is_semantically_realized
    (context : SemanticContext T)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalExclusions)
    (kineticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .kineticImpulses)
    (conditions : context.framework.LargeParticleConditions)
    (calculation : context.framework.RelaxationDragCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeParticleDrag := by
  have conditionsClaim :=
    atomClaim context .largeConditions .largeParticleConditions
      (by rfl) conditions
  have calculationClaim :=
    atomClaim context .dragCalculation .relaxationDragCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom largeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLargeParticleConditions, .stateLargeParticleSetup,
        .supplyRelaxationDragCalculation,
        .deriveLargeParticleSpread, .deriveCorrectedRelaxationFactor]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLargeParticleConditions
        .largeConditions (by decide) conditionsClaim
    · apply certifyPremiseAwareStep context .stateLargeParticleSetup
        [.kineticResult, .largeConditions] .largeSetup
          (by decide)
      intro premises
      have kineticFromPremises :=
        atomOfPremise context [.kineticResult, .largeConditions] premises
          .kineticResult .kineticVisibleMotionResult
            (by simp) (by rfl)
      have conditionsFromPremises :=
        atomOfPremise context [.kineticResult, .largeConditions]
          premises .largeConditions .largeParticleConditions
            (by simp) (by rfl)
      rcases conditionsFromPremises with
        ⟨valid, largeParticle, mediumResponse⟩
      exact atomClaim context .largeSetup .largeParticleSetup
        (by rfl)
          ⟨valid, largeParticle, mediumResponse,
            kineticFromPremises.2.2.2.1⟩
    · exact certifyPremiseFreeStep context
        .supplyRelaxationDragCalculation .dragCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLargeParticleSpread
        [.largeSetup, .dragCalculation] .largeSpread
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.largeSetup, .dragCalculation]
          premises .largeSetup .largeParticleSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.largeSetup, .dragCalculation]
          premises .dragCalculation .relaxationDragCalculation
            (by simp) (by rfl)
      exact atomClaim context .largeSpread .largeParticleSpreadResult
        (by rfl)
          (context.framework
            |>.relaxation_and_stokes_drag_give_approximate_large_particle_spread
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveCorrectedRelaxationFactor
        [.largeSpread] .correctedRelaxationFactor (by decide)
      intro premises
      have spreadFromPremises := atomOfPremise context
        [.largeSpread] premises .largeSpread .largeParticleSpreadResult
          (by simp) (by rfl)
      exact atomClaim context .correctedRelaxationFactor
        .correctedRelaxationApproximation (by rfl)
        (context.framework
          |>.original_relaxation_formulas_derive_distinct_corrected_prediction
            spreadFromPremises.2.2.2.2.2.2.2.2.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds largeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.kineticImpulses, .experimentalExclusions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact kineticCertificate
    · exact experimentalCertificate
  exact
    certifyRoute context .largeParticleDrag largeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem diffusion_route_is_semantically_realized
    (context : SemanticContext T)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalExclusions)
    (kineticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .kineticImpulses)
    (smallCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallParticlePersistence)
    (bridge : context.framework.SpreadRegimeBridge)
    (conditions : context.framework.DiffusionConditions)
    (calculation : context.framework.DiffusionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .diffusion := by
  have bridgeClaim :=
    atomClaim context .spreadBridge .spreadRegimeBridge
      (by rfl) bridge
  have conditionsClaim :=
    atomClaim context .diffusionConditions .diffusionConditions
      (by rfl) conditions
  have calculationClaim :=
    atomClaim context .diffusionCalculation .diffusionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom diffusionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpreadBridge, .stateDiffusionConditions,
        .stateDiffusionSetup,
        .supplyDiffusionCalculation, .deriveDiffusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSpreadBridge
        .spreadBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .stateDiffusionConditions
        .diffusionConditions (by decide) conditionsClaim
    · apply certifyPremiseAwareStep context .stateDiffusionSetup
        [.smallSpread, .spreadBridge, .diffusionConditions]
          .diffusionSetup (by decide)
      intro premises
      have smallFromPremises :=
        atomOfPremise context
          [.smallSpread, .spreadBridge, .diffusionConditions]
          premises .smallSpread .smallParticleSpreadResult
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.smallSpread, .spreadBridge, .diffusionConditions]
          premises .spreadBridge .spreadRegimeBridge
            (by simp) (by rfl)
      have conditionsFromPremises :=
        atomOfPremise context
          [.smallSpread, .spreadBridge, .diffusionConditions]
          premises .diffusionConditions .diffusionConditions
            (by simp) (by rfl)
      rcases conditionsFromPremises with ⟨valid, analogy⟩
      have diffusionSpread :=
        bridgeFromPremises
          (Or.inl ⟨smallFromPremises.2.2.1,
            smallFromPremises.2.2.2.1⟩)
      exact atomClaim context .diffusionSetup .diffusionSetup
        (by rfl)
          ⟨valid, diffusionSpread.1, diffusionSpread.2, analogy⟩
    · exact certifyPremiseFreeStep context .supplyDiffusionCalculation
        .diffusionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDiffusion
        [.diffusionSetup, .diffusionCalculation] .diffusionResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.diffusionSetup, .diffusionCalculation]
          premises .diffusionSetup .diffusionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.diffusionSetup, .diffusionCalculation]
          premises .diffusionCalculation .diffusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .diffusionResult .diffusionResult
        (by rfl)
          (context.framework
            |>.gas_kinetic_analogy_turns_stochastic_spread_into_diffusion
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds diffusionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.smallParticlePersistence, .kineticImpulses,
          .experimentalExclusions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact smallCertificate
    · exact kineticCertificate
    · exact experimentalCertificate
  exact
    certifyRoute context .diffusion diffusionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem suspension_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalExclusions)
    (kineticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .kineticImpulses)
    (smallCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallParticlePersistence)
    (diffusionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .diffusion)
    (bridge : context.framework.DiffusionToSuspensionBridge)
    (conditions : context.framework.SuspensionConditions)
    (calculation : context.framework.SuspensionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .suspensionStability := by
  have bridgeClaim :=
    atomClaim context .suspensionBridge .diffusionToSuspensionBridge
      (by rfl) bridge
  have conditionsClaim :=
    atomClaim context .suspensionConditions .suspensionConditions
      (by rfl) conditions
  have calculationClaim :=
    atomClaim context .suspensionCalculation .suspensionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSuspensionBridge, .stateSuspensionConditions,
        .stateSuspensionSetup,
        .supplySuspensionCalculation, .deriveStabilityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSuspensionBridge
        .suspensionBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .stateSuspensionConditions
        .suspensionConditions (by decide) conditionsClaim
    · apply certifyPremiseAwareStep context .stateSuspensionSetup
        [.diffusionResult, .suspensionBridge, .suspensionConditions]
          .suspensionSetup (by decide)
      intro premises
      have diffusionFromPremises :=
        atomOfPremise context
          [.diffusionResult, .suspensionBridge, .suspensionConditions]
          premises .diffusionResult .diffusionResult
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.diffusionResult, .suspensionBridge, .suspensionConditions]
          premises .suspensionBridge .diffusionToSuspensionBridge
            (by simp) (by rfl)
      have conditionsFromPremises :=
        atomOfPremise context
          [.diffusionResult, .suspensionBridge, .suspensionConditions]
          premises .suspensionConditions .suspensionConditions
            (by simp) (by rfl)
      rcases conditionsFromPremises with ⟨valid, gravity⟩
      exact atomClaim context .suspensionSetup .suspensionSetup
        (by rfl)
          ⟨valid, bridgeFromPremises diffusionFromPremises.2.2.1,
            gravity⟩
    · exact certifyPremiseFreeStep context .supplySuspensionCalculation
        .suspensionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStabilityResult
        [.suspensionSetup, .suspensionCalculation] .stabilityResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.suspensionSetup, .suspensionCalculation]
          premises .suspensionSetup .suspensionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.suspensionSetup, .suspensionCalculation]
          premises .suspensionCalculation .suspensionCalculation
            (by simp) (by rfl)
      exact atomClaim context .stabilityResult .stabilityResult
        (by rfl)
          (context.framework
            |>.diffusion_and_gravity_distinguish_real_and_apparent_stability
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stabilityRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.diffusion, .smallParticlePersistence, .kineticImpulses,
          .experimentalExclusions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact diffusionCertificate
    · exact smallCertificate
    · exact kineticCertificate
    · exact experimentalCertificate
  exact
    certifyRoute context .suspensionStability stabilityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalExclusions)
    (kineticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .kineticImpulses)
    (smallCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallParticlePersistence)
    (largeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeParticleDrag)
    (diffusionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .diffusion)
    (stabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .suspensionStability)
    (probabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .probabilityBranching)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedConclusion
        [.exclusionResult, .kineticResult, .smallSpread,
          .largeSpread, .diffusionResult, .stabilityResult,
          .predictiveBranching, .scopeAssessment]
        .qualifiedConclusion (by decide)
      intro premises
      have exclusionsFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .exclusionResult .namedMacroscopicCausesExcluded
            (by simp) (by rfl)
      have kineticFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .kineticResult .kineticVisibleMotionResult
            (by simp) (by rfl)
      have smallFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .smallSpread .smallParticleSpreadResult
            (by simp) (by rfl)
      have largeFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .largeSpread .largeParticleSpreadResult
            (by simp) (by rfl)
      have diffusionFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .diffusionResult .diffusionResult
            (by simp) (by rfl)
      have stabilityFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .stabilityResult .stabilityResult
            (by simp) (by rfl)
      have probabilityFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .predictiveBranching
            .predictiveCollisionExcessBranching
              (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.exclusionResult, .kineticResult, .smallSpread,
            .largeSpread, .diffusionResult, .stabilityResult,
            .predictiveBranching, .scopeAssessment]
          premises .scopeAssessment .scopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .qualifiedConclusion
        .qualifiedConclusion (by rfl)
          ⟨exclusionsFromPremises, kineticFromPremises,
            smallFromPremises, largeFromPremises,
            diffusionFromPremises, stabilityFromPremises,
            probabilityFromPremises,
            context.framework
              |>.paper_scope_retains_verification_and_approximation_limits
                scopeFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.experimentalExclusions, .kineticImpulses,
          .probabilityBranching, .smallParticlePersistence,
          .largeParticleDrag, .diffusion, .suspensionStability]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact experimentalCertificate
    · exact kineticCertificate
    · exact probabilityCertificate
    · exact smallCertificate
    · exact largeCertificate
    · exact diffusionCertificate
    · exact stabilityCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (record : context.framework.ExperimentalRecord)
    (assessment : context.framework.ExternalCauseAssessment)
    (kineticConditions : context.framework.KineticImpulseConditions)
    (kineticCalculation :
      context.framework.RandomExcessAndEquipartitionCalculation)
    (binomialSetup : context.framework.BinomialExcessBranchingSetup)
    (binomialCalculation :
      context.framework.BinomialPositiveSupportCalculation)
    (smallConditions : context.framework.SmallParticleConditions)
    (persistentCalculation : context.framework.PersistentPathCalculation)
    (largeConditions : context.framework.LargeParticleConditions)
    (dragCalculation : context.framework.RelaxationDragCalculation)
    (spreadBridge : context.framework.SpreadRegimeBridge)
    (diffusionConditions : context.framework.DiffusionConditions)
    (diffusionCalculation : context.framework.DiffusionCalculation)
    (suspensionBridge : context.framework.DiffusionToSuspensionBridge)
    (suspensionConditions : context.framework.SuspensionConditions)
    (suspensionCalculation : context.framework.SuspensionCalculation)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have experimentalCertificate :=
    experimental_exclusions_route_is_semantically_realized
      context record assessment
  have kineticCertificate :=
    kinetic_impulses_route_is_semantically_realized
      context experimentalCertificate kineticConditions kineticCalculation
  have probabilityCertificate :=
    probability_branching_route_is_semantically_realized
      context binomialSetup binomialCalculation
  have smallCertificate :=
    small_particle_route_is_semantically_realized
      context experimentalCertificate kineticCertificate
        smallConditions persistentCalculation
  have largeCertificate :=
    large_particle_route_is_semantically_realized
      context experimentalCertificate kineticCertificate
        largeConditions dragCalculation
  have diffusionCertificate :=
    diffusion_route_is_semantically_realized
      context experimentalCertificate kineticCertificate smallCertificate
        spreadBridge diffusionConditions diffusionCalculation
  have stabilityCertificate :=
    suspension_stability_route_is_semantically_realized
      context experimentalCertificate kineticCertificate smallCertificate
        diffusionCertificate suspensionBridge suspensionConditions
          suspensionCalculation
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context experimentalCertificate kineticCertificate smallCertificate
        largeCertificate diffusionCertificate stabilityCertificate
          probabilityCertificate scope
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.experimentalExclusions, .kineticImpulses,
        .probabilityBranching, .smallParticlePersistence,
        .largeParticleDrag, .diffusion, .suspensionStability, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact experimentalCertificate
  · exact kineticCertificate
  · exact probabilityCertificate
  · exact smallCertificate
  · exact largeCertificate
  · exact diffusionCertificate
  · exact stabilityCertificate
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.SmoluchowskiBrownian1906
