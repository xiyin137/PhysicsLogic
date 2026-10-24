import PhysicsLogic.Papers.GRW1986
import PhysicsLogic.Papers.GRW1986.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Ghirardi-Rimini-Weber 1986

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GRW1986

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : GRWTypes) where
  framework : LocalizationFramework T

namespace SemanticContext

variable {T : GRWTypes}

def ParameterLocalInputs (context : SemanticContext T) : Prop :=
  context.framework.UniversalConstituentSetup ∧
    context.framework.parameterChoiceSimultaneouslyAdmissible
      context.framework.microscopicRate
        context.framework.localizationAccuracy ∧
    context.framework.accuracyCorrespondsToDistance
      context.framework.localizationAccuracy
        context.framework.localizationDistance

def MeasurementLocalInputs (context : SemanticContext T) : Prop :=
  context.framework.measurementInteractionProducesPointerBranches
      context.framework.selectedIntervention
        context.framework.firstPointerBranch
          context.framework.secondPointerBranch ∧
    context.framework.pointerBranchPositionsDifferMacroscopically
      context.framework.firstPointerBranch
        context.framework.secondPointerBranch
          context.framework.localizationDistance ∧
    context.framework.macroscopicConstituentsDifferBetweenBranches
      context.framework.measuringApparatusSystem
        context.framework.firstPointerBranch
          context.framework.secondPointerBranch ∧
    context.framework.oneConstituentLocalizationDestroysBranchCoherence
      context.framework.elementaryLocalization
        context.framework.firstPointerBranch
          context.framework.secondPointerBranch ∧
    context.framework.RapidTriggeringBridge

def PhaseSpaceLocalInputs (context : SemanticContext T) : Prop :=
  context.framework.ParameterCalibrationSetup ∧
    context.framework.freeMacroscopicParticle
      context.framework.macroscopicObject context.framework.freeParticleRegime

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .masterEquationSetup =>
      context.framework.MacroscopicMasterEquationSetup
  | .localizationMasterFormulaPackage =>
      context.framework.LocalizationMasterFormulaPackageAt
  | .masterEquationCalculation =>
      context.framework.MacroscopicMasterEquationCalculation
  | .pureInitialStatisticalState =>
      context.framework.pureStatisticalState
        context.framework.initialStatisticalState
  | .tracePreservingMixtureDynamics =>
      context.framework.masterEquationTracePreserving
          context.framework.masterEquation ∧
        context.framework.masterEquationFormsForwardSemigroup
          context.framework.masterEquation ∧
        context.framework.ensembleEvolutionForwardDeterministic
          context.framework.masterEquation
            context.framework.macroscopicRegime ∧
        context.framework.ensembleDynamics.TotalDeterministicEvolution ∧
          context.framework.localizationTransformsPureStateToMixture
            context.framework.elementaryLocalization
              context.framework.initialStatisticalState
                context.framework.evolvedStatisticalState ∧
          context.framework.statisticalMixture
            context.framework.evolvedStatisticalState
  | .individualStochasticSetup =>
      context.framework.IndividualStochasticSetup
  | .individualBranchingCalculation =>
      context.framework.IndividualBranchingCalculation
  | .individualStochasticEvolution =>
      context.framework.ensembleDynamics.TotalDeterministicEvolution ∧
        context.framework.individualDynamics.ForwardBranchingAt
          context.framework.shortMacroscopicTime
            context.framework.initialIndividualState
  | .freeParticleSetup =>
      context.framework.FreeMacroscopicSetup
  | .freeParticleCalculation =>
      context.framework.FreeMacroscopicCalculation
  | .coherenceSuppressionAndClassicalMeans =>
      context.framework.coherenceExponentiallySuppressedBy
          context.framework.evolvedStatisticalState
            context.framework.macroscopicRate
              context.framework.localizationAccuracy
                context.framework.freeParticleRegime ∧
        context.framework.farSeparatedSuperpositionSuppressed
          context.framework.evolvedStatisticalState
            context.framework.localizationDistance
              context.framework.freeParticleRegime ∧
        context.framework.positionMeanFollowsClassicalMotion
          context.framework.evolvedStatisticalState
            context.framework.freeParticleRegime ∧
        context.framework.momentumMeanConserved
          context.framework.evolvedStatisticalState
            context.framework.freeParticleRegime ∧
        context.framework.spreadDifferenceNegligibleUntil
          context.framework.evolvedStatisticalState
            context.framework.shortMacroscopicTime
              context.framework.freeParticleRegime
  | .trajectorySetup =>
      context.framework.TrajectorySetup
  | .trajectoryCalculation =>
      context.framework.TrajectoryCalculation
  | .scopedTrajectoryDescription =>
      context.framework.TrajectoryResultAt
  | .constituentSetup =>
      context.framework.UniversalConstituentSetup
  | .macroscopicBranchPairSetup =>
      context.framework.MacroscopicBranchPairSetup
  | .amplificationCalculation =>
      context.framework.CompositeAmplificationCalculation
  | .amplifiedCenterOfMassDynamics =>
      context.framework.centerOfMassEquationHasSameForm
          context.framework.compositeSystem context.framework.masterEquation
            context.framework.macroscopicRate
              context.framework.macroscopicRegime ∧
        context.framework.centerOfMassDynamicsDerivedFromConstituents
          context.framework.compositeSystem
            context.framework.macroscopicRegime ∧
        context.framework.branchDecorrelationOccursAtAmplifiedRate
          context.framework.firstPointerBranch
            context.framework.secondPointerBranch
              context.framework.macroscopicRate
  | .rigidBodySetup =>
      context.framework.RigidBodySetup
  | .rigidBodyCalculation =>
      context.framework.RigidBodyCalculation
  | .rigidBodyReduction =>
      context.framework.internalAndCenterOfMassMotionsDecouple
          context.framework.compositeSystem context.framework.rigidBodyRegime ∧
        context.framework.internalStructureUnaffected
          context.framework.compositeSystem context.framework.rigidBodyRegime ∧
        context.framework.centerOfMassEquationHasSameForm
          context.framework.compositeSystem context.framework.masterEquation
            context.framework.macroscopicRate context.framework.rigidBodyRegime
  | .parameterLocalInputs =>
      context.ParameterLocalInputs
  | .parameterSetup =>
      context.framework.ParameterCalibrationSetup
  | .parameterCalculation =>
      context.framework.ParameterCalibrationCalculation
  | .microscopicMacroscopicSeparation =>
      context.framework.microscopicPredictionsAgreeWithStandard
          context.framework.grwDescription
            context.framework.standardQuantumDescription
              context.framework.microscopicRegime ∧
        context.framework.macroscopicSuppressionRapid
          context.framework.macroscopicObject
            context.framework.shortMacroscopicTime
              context.framework.macroscopicRegime ∧
        context.framework.macroscopicMotionClassicallyAccurateUntil
          context.framework.macroscopicObject
            context.framework.shortMacroscopicTime
              context.framework.macroscopicRegime ∧
        (context.framework.toMicroscopicMacroscopicUnificationContext
          |>.UnifiesAcrossDomains context.framework.grwDynamics
            .domainAppropriateBehavior context.framework.unifiedRegime)
  | .measurementLocalInputs =>
      context.MeasurementLocalInputs
  | .measurementSetup =>
      context.framework.MeasurementTriggerSetup
  | .measurementCalculation =>
      context.framework.MeasurementReductionCalculation
  | .pointerReduction =>
      context.framework.wavePacketReductionOccurs
          context.framework.selectedIntervention
            context.framework.selectedApparatus
              context.framework.measurementRegime ∧
        context.framework.pointerPositionDefinite
          context.framework.selectedPointer context.framework.selectedRecord
            context.framework.measurementRegime ∧
        context.framework.recordMadeDefiniteBy
          context.framework.grwDynamics context.framework.selectedRecord
            context.framework.measurementRegime
  | .energySetup =>
      context.framework.EnergyAssessmentSetup
  | .energyCalculation =>
      context.framework.EnergyIncreaseCalculation
  | .smallEnergyNonconservation =>
      context.framework.energyExpectationIncreasesBy
          context.framework.masterEquation context.framework.energyIncrease
            context.framework.longMicroscopicTime ∧
        ¬context.framework.energyExactlyConserved
          context.framework.masterEquation ∧
        context.framework.energyIncreaseEmpiricallyNegligible
          context.framework.energyIncrease context.framework.microscopicRegime ∧
        context.framework.temperatureIncreaseEmpiricallyNegligible
          context.framework.temperatureIncrease context.framework.macroscopicRegime
  | .phaseSpaceLocalInputs =>
      context.PhaseSpaceLocalInputs
  | .phaseSpaceSetup =>
      context.framework.PhaseSpaceApproximationSetup
  | .phaseSpaceCalculation =>
      context.framework.PhaseSpaceDiffusionCalculation
  | .stochasticClassicalMechanics =>
      context.framework.phaseSpaceDensityDerivedByApproximation
          context.framework.evolvedStatisticalState
            context.framework.selectedPhaseSpaceDensity
              context.framework.freeParticleRegime ∧
        context.framework.phaseSpaceDensityObeys
          context.framework.selectedPhaseSpaceDensity
            context.framework.selectedDiffusionEquation ∧
        context.framework.diffusionEquationHasClassicalLiouvilleDrift
          context.framework.selectedDiffusionEquation ∧
        context.framework.diffusionCoefficientsMacroscopicallySmall
          context.framework.selectedDiffusionEquation
            context.framework.macroscopicRegime ∧
        context.framework.diffusionEquationRetainsStochasticTerms
            context.framework.selectedDiffusionEquation
              context.framework.macroscopicRegime ∧
          context.framework.stochasticClassicalPhaseSpaceMechanics
            context.framework.selectedPhaseSpaceDensity
              context.framework.macroscopicRegime
  | .phaseSpaceExactnessBridge =>
      context.framework.PhaseSpaceRecoveryExactnessBridge
  | .effectiveClassicalRecovery =>
      context.framework.EffectiveClassicalRecoveryResult
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedScope =>
      ¬context.framework.localizationPhysicalOriginSupplied
          context.framework.elementaryLocalization ∧
        context.framework.analysisRestrictedToFreeOneDimensionalCase
          context.framework.freeParticleRegime ∧
        ¬context.framework.interactingMacroscopicCalculationSupplied
          context.framework.macroscopicRegime ∧
        context.framework.fullerMeasurementTreatmentDeferred
          context.framework.measurementRegime ∧
        ¬context.framework.measurementAnalysisExhaustive
          context.framework.measurementRegime

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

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
    (id : StepId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusionId))
    (holds : argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusionId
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

theorem ensemble_master_equation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MacroscopicMasterEquationSetup)
    (calculation : context.framework.MacroscopicMasterEquationCalculation)
    (pure :
      context.framework.pureStatisticalState
        context.framework.initialStatisticalState) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleMasterEquation := by
  have setupClaim :=
    atomClaim context .masterSetup .masterEquationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .masterCalculation .masterEquationCalculation
      (by rfl) calculation
  have pureClaim :=
    atomClaim context .pureInitialState .pureInitialStatisticalState
      (by rfl) pure
  have stepsSound :
      argument.StepsSound context.interpretAtom masterRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMasterSetup, .retainLocalizationMasterFormulaPackage,
        .supplyMasterCalculation,
        .statePureInitialState, .deriveMasterResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMasterSetup
        .masterSetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context
        .retainLocalizationMasterFormulaPackage
        [.masterSetup] .masterFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.masterSetup] premises
          .masterSetup .masterEquationSetup (by simp) (by rfl)
      exact atomClaim context .masterFormula
        .localizationMasterFormulaPackage (by rfl)
        (context.framework
          |>.master_equation_setup_retains_printed_localization_formulas
            setupFromPremises)
    · exact certifyPremiseFreeStep context .supplyMasterCalculation
        .masterCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .statePureInitialState
        .pureInitialState (by decide) pureClaim
    · apply certifyPremiseAwareStep context .deriveMasterResult
        [.masterSetup, .masterCalculation, .pureInitialState] .masterResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.masterSetup, .masterCalculation, .pureInitialState]
          premises .masterSetup .masterEquationSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.masterSetup, .masterCalculation, .pureInitialState]
          premises .masterCalculation .masterEquationCalculation
            (by simp) (by rfl)
      have pureFromPremises :=
        atomOfPremise context
          [.masterSetup, .masterCalculation, .pureInitialState]
          premises .pureInitialState .pureInitialStatisticalState
            (by simp) (by rfl)
      exact atomClaim context .masterResult
        .tracePreservingMixtureDynamics (by rfl)
          (context.framework
            |>.random_localization_yields_trace_preserving_mixture_dynamics
              setupFromPremises calculationFromPremises pureFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds masterRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .ensembleMasterEquation masterRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem individual_stochastic_process_route_is_semantically_realized
    (context : SemanticContext T)
    (masterCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleMasterEquation)
    (setup : context.framework.IndividualStochasticSetup)
    (calculation : context.framework.IndividualBranchingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .individualStochasticProcess := by
  have setupClaim :=
    atomClaim context .stochasticSetup .individualStochasticSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .stochasticCalculation .individualBranchingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stochasticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStochasticSetup, .supplyStochasticCalculation,
        .deriveStochasticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStochasticSetup
        .stochasticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStochasticCalculation
        .stochasticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStochasticResult
        [.masterResult, .stochasticSetup, .stochasticCalculation]
        .stochasticResult (by decide)
      intro premises
      have masterFromPremises :=
        atomOfPremise context
          [.masterResult, .stochasticSetup, .stochasticCalculation]
          premises .masterResult .tracePreservingMixtureDynamics
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.masterResult, .stochasticSetup, .stochasticCalculation]
          premises .stochasticSetup .individualStochasticSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.masterResult, .stochasticSetup, .stochasticCalculation]
          premises .stochasticCalculation .individualBranchingCalculation
            (by simp) (by rfl)
      exact atomClaim context .stochasticResult
        .individualStochasticEvolution (by rfl)
          ⟨masterFromPremises.2.2.2.1,
            calculationFromPremises setupFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stochasticRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.ensembleMasterEquation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact masterCertificate
  exact
    certifyRoute context .individualStochasticProcess
      stochasticRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem free_macroscopic_behavior_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FreeMacroscopicSetup)
    (calculation : context.framework.FreeMacroscopicCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freeMacroscopicBehavior := by
  have setupClaim :=
    atomClaim context .freeSetup .freeParticleSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .freeCalculation .freeParticleCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom freeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFreeSetup, .supplyFreeCalculation, .deriveFreeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFreeSetup
        .freeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFreeCalculation
        .freeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFreeResult
        [.freeSetup, .freeCalculation] .freeResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.freeSetup, .freeCalculation]
          premises .freeSetup .freeParticleSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.freeSetup, .freeCalculation]
          premises .freeCalculation .freeParticleCalculation
            (by simp) (by rfl)
      exact atomClaim context .freeResult
        .coherenceSuppressionAndClassicalMeans (by rfl)
          (context.framework
            |>.free_particle_solution_suppresses_far_coherence_and_tracks_classical_means
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds freeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .freeMacroscopicBehavior
      freeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem trajectory_description_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.TrajectorySetup)
    (calculation : context.framework.TrajectoryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .trajectoryDescription := by
  have setupClaim :=
    atomClaim context .trajectorySetup .trajectorySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .trajectoryCalculation .trajectoryCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom trajectoryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTrajectorySetup, .supplyTrajectoryCalculation,
        .deriveTrajectoryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTrajectorySetup
        .trajectorySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTrajectoryCalculation
        .trajectoryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTrajectoryResult
        [.trajectorySetup, .trajectoryCalculation] .trajectoryResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.trajectorySetup, .trajectoryCalculation]
          premises .trajectorySetup .trajectorySetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.trajectorySetup, .trajectoryCalculation]
          premises .trajectoryCalculation .trajectoryCalculation
            (by simp) (by rfl)
      exact atomClaim context .trajectoryResult
        .scopedTrajectoryDescription (by rfl)
          (context.framework
            |>.selective_evolution_defines_scoped_macroscopic_trajectories
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds trajectoryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .trajectoryDescription
      trajectoryRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem constituent_amplification_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.UniversalConstituentSetup)
    (branchSetup : context.framework.MacroscopicBranchPairSetup)
    (calculation : context.framework.CompositeAmplificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .constituentAmplification := by
  have setupClaim :=
    atomClaim context .constituentSetup .constituentSetup (by rfl) setup
  have branchSetupClaim :=
    atomClaim context .branchPairSetup .macroscopicBranchPairSetup
      (by rfl) branchSetup
  have calculationClaim :=
    atomClaim context .amplificationCalculation .amplificationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom amplificationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConstituentSetup, .stateMacroscopicBranchPairSetup,
        .supplyAmplificationCalculation, .deriveAmplificationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConstituentSetup
        .constituentSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateMacroscopicBranchPairSetup
        .branchPairSetup (by decide) branchSetupClaim
    · exact certifyPremiseFreeStep context .supplyAmplificationCalculation
        .amplificationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAmplificationResult
        [.constituentSetup, .branchPairSetup, .amplificationCalculation]
        .amplificationResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.constituentSetup, .branchPairSetup,
            .amplificationCalculation]
          premises .constituentSetup .constituentSetup (by simp) (by rfl)
      have branchFromPremises :=
        atomOfPremise context
          [.constituentSetup, .branchPairSetup,
            .amplificationCalculation]
          premises .branchPairSetup .macroscopicBranchPairSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.constituentSetup, .branchPairSetup,
            .amplificationCalculation]
          premises .amplificationCalculation .amplificationCalculation
            (by simp) (by rfl)
      exact atomClaim context .amplificationResult
        .amplifiedCenterOfMassDynamics (by rfl)
          (context.framework
            |>.constituent_localizations_amplify_and_induce_center_of_mass_dynamics
              setupFromPremises branchFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds amplificationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .constituentAmplification
      amplificationRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem rigid_body_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RigidBodySetup)
    (calculation : context.framework.RigidBodyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rigidBodyReduction := by
  have setupClaim :=
    atomClaim context .rigidSetup .rigidBodySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .rigidCalculation .rigidBodyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom rigidRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRigidSetup, .supplyRigidCalculation, .deriveRigidResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRigidSetup
        .rigidSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRigidCalculation
        .rigidCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRigidResult
        [.rigidSetup, .rigidCalculation] .rigidResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.rigidSetup, .rigidCalculation]
          premises .rigidSetup .rigidBodySetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.rigidSetup, .rigidCalculation]
          premises .rigidCalculation .rigidBodyCalculation
            (by simp) (by rfl)
      exact atomClaim context .rigidResult .rigidBodyReduction
        (by rfl)
          (context.framework
            |>.rigid_body_approximation_localizes_center_of_mass_without_internal_damage
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rigidRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .rigidBodyReduction
      rigidRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem parameter_calibration_route_is_semantically_realized
    (context : SemanticContext T)
    (freeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .freeMacroscopicBehavior)
    (trajectoryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trajectoryDescription)
    (amplificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .constituentAmplification)
    (rigidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rigidBodyReduction)
    (inputs : context.ParameterLocalInputs)
    (calculation : context.framework.ParameterCalibrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parameterCalibration := by
  have inputsClaim :=
    atomClaim context .parameterInputs .parameterLocalInputs
      (by rfl) inputs
  have calculationClaim :=
    atomClaim context .parameterCalculation .parameterCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom parameterRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParameterInputs, .deriveParameterSetup,
        .supplyParameterCalculation,
        .deriveParameterResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateParameterInputs
        .parameterInputs (by decide) inputsClaim
    · apply certifyPremiseAwareStep context .deriveParameterSetup
        [.freeResult, .trajectoryResult, .amplificationResult,
          .rigidResult, .parameterInputs]
        .parameterSetup (by decide)
      intro premises
      have freeFromPremises :=
        atomOfPremise context
          [.freeResult, .trajectoryResult, .amplificationResult,
            .rigidResult, .parameterInputs]
          premises .freeResult .coherenceSuppressionAndClassicalMeans
            (by simp) (by rfl)
      have trajectoryFromPremises :=
        atomOfPremise context
          [.freeResult, .trajectoryResult, .amplificationResult,
            .rigidResult, .parameterInputs]
          premises .trajectoryResult .scopedTrajectoryDescription
            (by simp) (by rfl)
      have amplificationFromPremises :=
        atomOfPremise context
          [.freeResult, .trajectoryResult, .amplificationResult,
            .rigidResult, .parameterInputs]
          premises .amplificationResult .amplifiedCenterOfMassDynamics
            (by simp) (by rfl)
      have rigidFromPremises :=
        atomOfPremise context
          [.freeResult, .trajectoryResult, .amplificationResult,
            .rigidResult, .parameterInputs]
          premises .rigidResult .rigidBodyReduction (by simp) (by rfl)
      have inputsFromPremises :=
        atomOfPremise context
          [.freeResult, .trajectoryResult, .amplificationResult,
            .rigidResult, .parameterInputs]
          premises .parameterInputs .parameterLocalInputs
            (by simp) (by rfl)
      have basis : context.framework.ParameterCalibrationBasis :=
        ⟨freeFromPremises.2.1, trajectoryFromPremises.2.2.1,
          trajectoryFromPremises.2.2.2, amplificationFromPremises.2.2,
          rigidFromPremises.2.1⟩
      exact atomClaim context .parameterSetup .parameterSetup
        (by rfl)
          ⟨basis, inputsFromPremises.2.1, inputsFromPremises.2.2⟩
    · exact certifyPremiseFreeStep context .supplyParameterCalculation
        .parameterCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveParameterResult
        [.parameterInputs, .amplificationResult, .parameterSetup,
          .parameterCalculation] .parameterResult
          (by decide)
      intro premises
      have inputsFromPremises :=
        atomOfPremise context
          [.parameterInputs, .amplificationResult, .parameterSetup,
            .parameterCalculation]
          premises .parameterInputs .parameterLocalInputs
            (by simp) (by rfl)
      have amplificationFromPremises :=
        atomOfPremise context
          [.parameterInputs, .amplificationResult, .parameterSetup,
            .parameterCalculation]
          premises .amplificationResult .amplifiedCenterOfMassDynamics
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.parameterInputs, .amplificationResult, .parameterSetup,
            .parameterCalculation]
          premises .parameterSetup .parameterSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.parameterInputs, .amplificationResult, .parameterSetup,
            .parameterCalculation]
          premises .parameterCalculation .parameterCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.one_parameter_choice_separates_microscopic_and_macroscopic_behavior
            setupFromPremises calculationFromPremises
      have unification :=
        context.framework
          |>.one_grw_dynamics_and_parameter_choice_unify_micro_macro_behavior
            inputsFromPremises.1 amplificationFromPremises.2.1
              setupFromPremises calculationFromPremises
      exact atomClaim context .parameterResult
        .microscopicMacroscopicSeparation (by rfl)
          ⟨result.1, result.2.1, result.2.2, unification⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parameterRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.freeMacroscopicBehavior, .trajectoryDescription,
          .constituentAmplification, .rigidBodyReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact freeCertificate
    · exact trajectoryCertificate
    · exact amplificationCertificate
    · exact rigidCertificate
  exact
    certifyRoute context .parameterCalibration
      parameterRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem measurement_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (freeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .freeMacroscopicBehavior)
    (trajectoryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trajectoryDescription)
    (amplificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .constituentAmplification)
    (rigidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rigidBodyReduction)
    (parameterCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parameterCalibration)
    (inputs : context.MeasurementLocalInputs)
    (calculation : context.framework.MeasurementReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measurementReduction := by
  have inputsClaim :=
    atomClaim context .measurementInputs .measurementLocalInputs
      (by rfl) inputs
  have calculationClaim :=
    atomClaim context .measurementCalculation .measurementCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom measurementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeasurementInputs, .deriveMeasurementSetup,
        .supplyMeasurementCalculation,
        .deriveMeasurementResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMeasurementInputs
        .measurementInputs (by decide) inputsClaim
    · apply certifyPremiseAwareStep context .deriveMeasurementSetup
        [.amplificationResult, .parameterResult, .measurementInputs]
        .measurementSetup (by decide)
      intro premises
      have amplificationFromPremises :=
        atomOfPremise context
          [.amplificationResult, .parameterResult, .measurementInputs]
          premises .amplificationResult .amplifiedCenterOfMassDynamics
            (by simp) (by rfl)
      have parameterFromPremises :=
        atomOfPremise context
          [.amplificationResult, .parameterResult, .measurementInputs]
          premises .parameterResult .microscopicMacroscopicSeparation
            (by simp) (by rfl)
      have inputsFromPremises :=
        atomOfPremise context
          [.amplificationResult, .parameterResult, .measurementInputs]
          premises .measurementInputs .measurementLocalInputs
            (by simp) (by rfl)
      exact atomClaim context .measurementSetup .measurementSetup
        (by rfl)
          ⟨inputsFromPremises.1, inputsFromPremises.2.1,
            inputsFromPremises.2.2.1, inputsFromPremises.2.2.2.1,
            amplificationFromPremises.2.2,
            inputsFromPremises.2.2.2.2 parameterFromPremises.2.1⟩
    · exact certifyPremiseFreeStep context .supplyMeasurementCalculation
        .measurementCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMeasurementResult
        [.measurementSetup, .measurementCalculation] .measurementResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.measurementSetup, .measurementCalculation]
          premises .measurementSetup .measurementSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.measurementSetup, .measurementCalculation]
          premises .measurementCalculation .measurementCalculation
            (by simp) (by rfl)
      exact atomClaim context .measurementResult .pointerReduction
        (by rfl)
          (context.framework
            |>.amplified_localization_yields_scoped_pointer_reduction
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds measurementRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.constituentAmplification, .parameterCalibration,
          .freeMacroscopicBehavior, .trajectoryDescription,
          .rigidBodyReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact amplificationCertificate
    · exact parameterCertificate
    · exact freeCertificate
    · exact trajectoryCertificate
    · exact rigidCertificate
  exact
    certifyRoute context .measurementReduction
      measurementRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem energy_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EnergyAssessmentSetup)
    (calculation : context.framework.EnergyIncreaseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .energyAssessment := by
  have setupClaim :=
    atomClaim context .energySetup .energySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .energyCalculation .energyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom energyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEnergySetup, .supplyEnergyCalculation, .deriveEnergyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEnergySetup
        .energySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEnergyCalculation
        .energyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEnergyResult
        [.energySetup, .energyCalculation] .energyResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.energySetup, .energyCalculation]
          premises .energySetup .energySetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.energySetup, .energyCalculation]
          premises .energyCalculation .energyCalculation
            (by simp) (by rfl)
      exact atomClaim context .energyResult .smallEnergyNonconservation
        (by rfl)
          (context.framework
            |>.energy_nonconservation_is_explicit_but_parametrically_small
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds energyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .energyAssessment
      energyRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem phase_space_classical_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (freeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .freeMacroscopicBehavior)
    (inputs : context.PhaseSpaceLocalInputs)
    (calculation : context.framework.PhaseSpaceDiffusionCalculation)
    (exactnessBridge : context.framework.PhaseSpaceRecoveryExactnessBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseSpaceClassicalLimit := by
  have inputsClaim :=
    atomClaim context .phaseSpaceInputs .phaseSpaceLocalInputs
      (by rfl) inputs
  have calculationClaim :=
    atomClaim context .phaseSpaceCalculation .phaseSpaceCalculation
      (by rfl) calculation
  have exactnessBridgeClaim :=
    atomClaim context .phaseSpaceExactnessBridge .phaseSpaceExactnessBridge
      (by rfl) exactnessBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom phaseSpaceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePhaseSpaceInputs, .derivePhaseSpaceSetup,
        .supplyPhaseSpaceCalculation,
        .derivePhaseSpaceResult, .supplyPhaseSpaceExactnessBridge,
        .deriveEffectiveClassicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePhaseSpaceInputs
        .phaseSpaceInputs (by decide) inputsClaim
    · apply certifyPremiseAwareStep context .derivePhaseSpaceSetup
        [.freeResult, .phaseSpaceInputs] .phaseSpaceSetup
          (by decide)
      intro premises
      have freeFromPremises :=
        atomOfPremise context [.freeResult, .phaseSpaceInputs]
          premises .freeResult .coherenceSuppressionAndClassicalMeans
            (by simp) (by rfl)
      have inputsFromPremises :=
        atomOfPremise context [.freeResult, .phaseSpaceInputs]
          premises .phaseSpaceInputs .phaseSpaceLocalInputs
            (by simp) (by rfl)
      exact atomClaim context .phaseSpaceSetup .phaseSpaceSetup
        (by rfl)
          ⟨inputsFromPremises.1, inputsFromPremises.2,
            freeFromPremises.2.2.1, freeFromPremises.2.2.2.2⟩
    · exact certifyPremiseFreeStep context .supplyPhaseSpaceCalculation
        .phaseSpaceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePhaseSpaceResult
        [.phaseSpaceSetup, .phaseSpaceCalculation] .phaseSpaceResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.phaseSpaceSetup, .phaseSpaceCalculation]
          premises .phaseSpaceSetup .phaseSpaceSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.phaseSpaceSetup, .phaseSpaceCalculation]
          premises .phaseSpaceCalculation .phaseSpaceCalculation
            (by simp) (by rfl)
      exact atomClaim context .phaseSpaceResult
        .stochasticClassicalMechanics (by rfl)
          (context.framework
            |>.approximated_macroscopic_state_obeys_small_diffusion_classical_mechanics
              setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyPhaseSpaceExactnessBridge
        .phaseSpaceExactnessBridge (by decide) exactnessBridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveEffectiveClassicalResult
        [.phaseSpaceSetup, .phaseSpaceCalculation,
          .phaseSpaceExactnessBridge]
        .effectiveClassicalResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.phaseSpaceSetup, .phaseSpaceCalculation,
            .phaseSpaceExactnessBridge]
          premises .phaseSpaceSetup .phaseSpaceSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.phaseSpaceSetup, .phaseSpaceCalculation,
            .phaseSpaceExactnessBridge]
          premises .phaseSpaceCalculation .phaseSpaceCalculation
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.phaseSpaceSetup, .phaseSpaceCalculation,
            .phaseSpaceExactnessBridge]
          premises .phaseSpaceExactnessBridge .phaseSpaceExactnessBridge
            (by simp) (by rfl)
      exact atomClaim context .effectiveClassicalResult
        .effectiveClassicalRecovery (by rfl)
          (context.framework
            |>.phase_space_route_realizes_effective_but_not_exact_classical_recovery
              setupFromPremises calculationFromPremises
                bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds phaseSpaceRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.freeMacroscopicBehavior]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact freeCertificate
  exact
    certifyRoute context .phaseSpaceClassicalLimit
      phaseSpaceRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .scope := by
  have assessmentClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.scopeAssessment] .scopeResult (by decide)
      intro premises
      have assessmentFromPremises :=
        atomOfPremise context [.scopeAssessment]
          premises .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeResult .qualifiedScope
        (by rfl)
          (context.framework
            |>.paper_scope_retains_postulate_approximations_and_deferred_measurement
              assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (masterSetup : context.framework.MacroscopicMasterEquationSetup)
    (masterCalculation :
      context.framework.MacroscopicMasterEquationCalculation)
    (pure :
      context.framework.pureStatisticalState
        context.framework.initialStatisticalState)
    (stochasticSetup : context.framework.IndividualStochasticSetup)
    (stochasticCalculation :
      context.framework.IndividualBranchingCalculation)
    (freeSetup : context.framework.FreeMacroscopicSetup)
    (freeCalculation : context.framework.FreeMacroscopicCalculation)
    (trajectorySetup : context.framework.TrajectorySetup)
    (trajectoryCalculation : context.framework.TrajectoryCalculation)
    (constituentSetup : context.framework.UniversalConstituentSetup)
    (branchSetup : context.framework.MacroscopicBranchPairSetup)
    (amplificationCalculation :
      context.framework.CompositeAmplificationCalculation)
    (rigidSetup : context.framework.RigidBodySetup)
    (rigidCalculation : context.framework.RigidBodyCalculation)
    (parameterInputs : context.ParameterLocalInputs)
    (parameterCalculation :
      context.framework.ParameterCalibrationCalculation)
    (measurementInputs : context.MeasurementLocalInputs)
    (measurementCalculation :
      context.framework.MeasurementReductionCalculation)
    (energySetup : context.framework.EnergyAssessmentSetup)
    (energyCalculation : context.framework.EnergyIncreaseCalculation)
    (phaseSpaceInputs : context.PhaseSpaceLocalInputs)
    (phaseSpaceCalculation :
      context.framework.PhaseSpaceDiffusionCalculation)
    (exactnessBridge :
      context.framework.PhaseSpaceRecoveryExactnessBridge)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have master :=
    ensemble_master_equation_route_is_semantically_realized
      context masterSetup masterCalculation pure
  have stochastic :=
    individual_stochastic_process_route_is_semantically_realized
      context master stochasticSetup stochasticCalculation
  have free :=
    free_macroscopic_behavior_route_is_semantically_realized
      context freeSetup freeCalculation
  have trajectory :=
    trajectory_description_route_is_semantically_realized
      context trajectorySetup trajectoryCalculation
  have amplification :=
    constituent_amplification_route_is_semantically_realized
      context constituentSetup branchSetup amplificationCalculation
  have rigid :=
    rigid_body_reduction_route_is_semantically_realized
      context rigidSetup rigidCalculation
  have parameter :=
    parameter_calibration_route_is_semantically_realized
      context free trajectory amplification rigid parameterInputs
        parameterCalculation
  have measurement :=
    measurement_reduction_route_is_semantically_realized
      context free trajectory amplification rigid parameter
        measurementInputs measurementCalculation
  have energy :=
    energy_assessment_route_is_semantically_realized
      context energySetup energyCalculation
  have phaseSpace :=
    phase_space_classical_limit_route_is_semantically_realized
      context free phaseSpaceInputs phaseSpaceCalculation exactnessBridge
  have scope :=
    scope_route_is_semantically_realized context scopeAssessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.ensembleMasterEquation, .individualStochasticProcess,
      .freeMacroscopicBehavior, .trajectoryDescription,
      .constituentAmplification, .rigidBodyReduction,
      .parameterCalibration, .measurementReduction,
      .energyAssessment, .phaseSpaceClassicalLimit, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact master
  · exact stochastic
  · exact free
  · exact trajectory
  · exact amplification
  · exact rigid
  · exact parameter
  · exact measurement
  · exact energy
  · exact phaseSpace
  · exact scope

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.GRW1986
