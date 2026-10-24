import PhysicsLogic.Papers.Bohm1952
import PhysicsLogic.Papers.Bohm1952.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bohm 1952

Every source-map atom is interpreted in paper-local semantics, and every
declared route has a checked realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohm1952

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BohmTypes) where
  framework : HiddenVariableFramework T
  observableSector : T.Observable → Prop

namespace SemanticContext

variable {T : BohmTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .schrodingerPolarSetup =>
      context.framework.SchrodingerPolarSetup
  | .polarDecompositionCalculation =>
      context.framework.PolarDecompositionCalculation
  | .printedPolarReductionFormulaBundle =>
      context.framework.PrintedPolarReductionFormulaBundle
  | .continuityAndQuantumHamiltonJacobi =>
      context.framework.quantumPotentialIdentity
          context.framework.selectedAmplitude
            context.framework.selectedQuantumPotential ∧
        context.framework.selectedQuantumPotential =
            context.framework.quantumPotentialOf
              context.framework.selectedAmplitude ∧
          context.framework.quantumHamiltonJacobiEquation
            context.framework.selectedAmplitude context.framework.selectedPhase
              context.framework.selectedQuantumPotential
                context.framework.atomicRegime ∧
          context.framework.waveDensityContinuityEquation
            context.framework.selectedWaveDensity
              context.framework.selectedPhase context.framework.atomicRegime ∧
            context.framework.PrintedPolarReductionFormulaBundle
  | .configurationGuidancePostulates =>
      context.framework.ConfigurationGuidancePostulates
  | .trajectoryExistenceUniquenessCalculation =>
      context.framework.TrajectoryExistenceUniquenessCalculation
  | .deterministicContinuousMotion =>
      context.framework.actualConfigurationAt
          context.framework.electronSystem
            context.framework.selectedConfiguration
              context.framework.initialTime context.framework.atomicRegime ∧
        context.framework.guidanceRelation
          context.framework.selectedPhase
            context.framework.selectedConfiguration
              context.framework.selectedMomentum
                context.framework.atomicRegime ∧
          context.framework.quantumPotentialActsOn
            context.framework.selectedQuantumPotential
              context.framework.electronSystem
                context.framework.selectedConfiguration
                  context.framework.atomicRegime ∧
            context.framework.selectedDynamics.UniqueForwardEvolutionAt
                context.framework.selectedTime context.framework.selectedState ∧
              context.framework.selectedDynamics.ForwardDeterministic ∧
                context.framework.continuousTrajectory
                  context.framework.selectedState context.framework.atomicRegime ∧
                  context.framework.SelectedGuidanceKinematicsAt
                    ∧ context.framework.ActualSelectedTrajectory
  | .stationaryStateSetup =>
      context.framework.StationaryStateSetup
  | .stationaryStateCalculation =>
      context.framework.StationaryStateCalculation
  | .twoSlitSetup =>
      context.framework.TwoSlitSetup
  | .twoSlitCalculation =>
      context.framework.TwoSlitCalculation
  | .oneParticleExampleConclusions =>
      context.framework.particleAtRest context.framework.selectedState ∧
        context.framework.nonzeroEnergyState context.framework.selectedState ∧
          context.framework.energyCarriedByQuantumPotential
              context.framework.selectedState ∧
            context.framework.definiteSlitPassage
                context.framework.selectedConfiguration ∧
              ¬context.framework.slitPassagePredictable
                  context.framework.selectedConfiguration ∧
                context.framework.interferencePatternProduced
                    context.framework.selectedWave ∧
                  context.framework.waveMediatesSlitDependence
                    context.framework.selectedWave ∧
                    context.framework.SelectedStationaryEnergyBalanceAt
  | .manyBodySetup =>
      context.framework.ManyBodySetup
  | .manyBodyCalculation =>
      context.framework.ManyBodyCalculation
  | .configurationSpaceNonlocality =>
      context.framework.localMotionDependsOnRemoteConfiguration
          context.framework.selectedWave ∧
        context.framework.effectiveManyBodyInteraction
          context.framework.selectedWave
  | .transitionPacketSetup =>
      context.framework.TransitionPacketSetup
  | .transitionPacketCalculation =>
      context.framework.TransitionPacketCalculation
  | .correlatedQuantizedTransition =>
      context.framework.quantizedTransferInSelectedBranch
          context.framework.selectedBranch ∧
        context.framework.unoccupiedBranchesDynamicallyIrrelevant
          context.framework.selectedConfiguration
            context.framework.selectedBranch context.framework.selectedWave ∧
          context.framework.outcomeProbability
              context.framework.selectedEnsemble
                context.framework.selectedOutcome =
            context.framework.outcomeWeight
              context.framework.selectedWave context.framework.selectedOutcome
  | .measurementPacketSetup =>
      context.framework.MeasurementPacketSetup
  | .measurementPacketCalculation =>
      context.framework.MeasurementPacketCalculation
  | .effectiveCollapseWithoutFundamentalCollapse =>
      context.framework.recordDefiniteInOccupiedBranch
          context.framework.selectedRecord context.framework.selectedBranch
            context.framework.measurementRegime ∧
        context.framework.effectiveWaveIsOccupiedBranch
          context.framework.selectedWave context.framework.selectedBranch
            context.framework.measurementRegime ∧
          context.framework.unoccupiedBranchesDynamicallyIrrelevant
            context.framework.selectedConfiguration
              context.framework.selectedBranch context.framework.selectedWave ∧
            ¬context.framework.fundamentalWaveCollapseOccurs
              context.framework.selectedWave
                context.framework.measurementRegime ∧
              context.framework.standardOutcomeStatisticsRecovered
                context.framework.selectedWave
                  context.framework.selectedEnsemble
                    context.framework.measurementRegime ∧
                context.framework.SelectedApparatusPacketMeasurementAt
  | .equivarianceSetup =>
      context.framework.EquivarianceSetup
  | .equivarianceCalculation =>
      context.framework.EquivarianceCalculation
  | .equilibriumPreservation =>
      (context.framework.actualEnsembleLawAt
          context.framework.selectedEnsemble context.framework.selectedTime =
        context.framework.actualBornLawAt context.framework.selectedWave context.framework.selectedTime) ∧
      context.framework.ActualGuidedEnsemble
  | .relaxationAssessment =>
      context.framework.RelaxationAssessment
  | .qualifiedRelaxationClaim =>
      context.framework.actualEnsembleLawAt
          context.framework.selectedEnsemble context.framework.selectedTime =
          context.framework.actualBornLawAt context.framework.selectedWave context.framework.selectedTime ∧
        context.framework.relaxationTowardWaveDensityExpected
            context.framework.selectedEnsemble
              context.framework.quantumEquilibriumRegime ∧
          ¬context.framework.detailedRelaxationProofSupplied
            context.framework.selectedEnsemble
              context.framework.quantumEquilibriumRegime
  | .standardMomentumMeasurementRun =>
      context.framework.StandardMomentumMeasurementRun
  | .contextualObservableCalculation =>
      context.framework.ContextualObservableCalculation
  | .contextualMomentumConclusion =>
      context.framework.quantityHasValue
          context.framework.actualMomentumQuantity
            context.framework.electronSystem context.framework.selectedState
              context.framework.actualMomentumValue ∧
        context.framework.measuredValue ≠
            context.framework.actualMomentumValue ∧
          context.framework.valueIndicationContext.UnfaithfullyMeasuresAt
            context.framework.standardProcedure
              context.framework.actualMomentumQuantity
                context.framework.electronSystem
                  context.framework.measurementRegime ∧
            context.framework.standardMeasurementTransformsWave
              context.framework.standardProcedure
                context.framework.selectedWave ∧
              context.framework.apparatusContextAffectsOutcome
                context.framework.selectedApparatus
                  context.framework.standardMomentumObservable
                    context.framework.measuredValue ∧
                context.framework.SelectedContextualMomentumMeasurementAt
  | .eprSetup =>
      context.framework.EPRSetup
  | .eprCalculation =>
      context.framework.EPRCalculation
  | .nonlocalInfluenceWithoutEquilibriumSignal =>
      context.framework.distantChoiceChangesConditionalMotion
          context.framework.selectedWave ∧
        context.framework.instantaneousConfigurationSpaceInfluence
            context.framework.selectedWave ∧
          ¬context.framework.controllableSignalTransmitted
            context.framework.selectedWave
              context.framework.quantumEquilibriumRegime ∧
            context.framework.standardPredictionsRelativisticallyConsistent
              context.framework.selectedWave
                context.framework.relativisticRegime ∧
              context.framework.SelectedEPRSourceCorrelationsAt
  | .radiationFieldSetup =>
      context.framework.RadiationFieldSetup
  | .radiationFieldCalculation =>
      context.framework.RadiationFieldCalculation
  | .radiationQuantumConclusion =>
      context.framework.radiationQuantumPotentialModifiesFieldEquation
          context.framework.selectedWave ∧
        context.framework.photoelectricPacketsSeparate
            context.framework.selectedWave ∧
          context.framework.comptonPacketsSeparate
              context.framework.selectedWave ∧
            context.framework.radiationEnergyTransferQuantized
                context.framework.selectedWave ∧
              context.framework.radiationProbabilitiesStandard
                context.framework.selectedWave
  | .completionSetup =>
      context.framework.CompletionSetup context.observableSector
  | .supplementedDeterministicCompletion =>
      context.framework.EstablishedDescriptiveCompletionTransition ∧
        (context.framework.toSupplementedCompletionContext
          |>.SupplementedDeterministicCompletionAt
            context.framework.waveOnlyDescription
              context.framework.completedDescription
                context.framework.configurationSupplement
                  context.framework.selectedDynamics
                    context.framework.atomicRegime context.observableSector)
  | .predictiveBranchingSetup =>
      context.framework.PredictiveBranchingSetup
  | .individualOutcomeDetermination =>
      context.framework.IndividualOutcomeDetermination
  | .probabilisticPredictionWithDeterminateOutcome =>
      context.framework.probabilisticDescription.PredictivelyBranchesAt
          context.framework.waveOnlyDescription
            context.framework.selectedState ∧
        ¬context.framework.possibilityContext.OnticallyBranchesAt
          context.framework.selectedState
  | .paperScopeAssessment =>
      context.framework.PaperScopeAssessment
  | .qualifiedEmpiricalScope =>
      context.framework.standardTheoryApplicableIn
          context.framework.atomicRegime ∧
        ¬context.framework.interpretationsExperimentallyDistinguishableIn
            context.framework.atomicRegime ∧
          context.framework.shortDistanceModificationProposedIn
              context.framework.shortDistanceRegime ∧
            ¬context.framework.shortDistanceModificationEstablishedIn
                context.framework.shortDistanceRegime ∧
              ¬context.framework.relativisticCompletionSuppliedIn
                context.framework.shortDistanceRegime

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
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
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
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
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

theorem schrodinger_decomposition_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SchrodingerPolarSetup)
    (calculation : context.framework.PolarDecompositionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .schrodingerDecomposition := by
  have setupClaim :=
    atomClaim context .polarSetup .schrodingerPolarSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .polarCalculation .polarDecompositionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom schrodingerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePolarSetup, .supplyPolarCalculation,
        .retainPolarFormula, .derivePolarConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePolarSetup .polarSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPolarCalculation
        .polarCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainPolarFormula
        [.polarSetup, .polarCalculation] .polarFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.polarSetup, .polarCalculation] premises .polarSetup
          .schrodingerPolarSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.polarSetup, .polarCalculation] premises .polarCalculation
          .polarDecompositionCalculation (by simp) (by rfl)
      exact atomClaim context .polarFormula
        .printedPolarReductionFormulaBundle (by rfl)
          (context.framework
            |>.polar_decomposition_calculation_retains_printed_equations_five_six_and_eight
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .derivePolarConclusion
        [.polarSetup, .polarCalculation, .polarFormula]
          .polarConclusion (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.polarSetup, .polarCalculation, .polarFormula] premises .polarSetup
          .schrodingerPolarSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.polarSetup, .polarCalculation, .polarFormula]
          premises .polarCalculation
          .polarDecompositionCalculation (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.polarSetup, .polarCalculation, .polarFormula]
          premises .polarFormula .printedPolarReductionFormulaBundle
            (by simp) (by rfl)
      exact atomClaim context .polarConclusion
        .continuityAndQuantumHamiltonJacobi (by rfl)
        (context.framework
          |>.schrodinger_polar_decomposition_yields_continuity_and_quantum_hamilton_jacobi
            setupFromPremises calculationFromPremises formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds schrodingerRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .schrodingerDecomposition schrodingerRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem configuration_guidance_route_is_semantically_realized
    (context : SemanticContext T)
    (postulates : context.framework.ConfigurationGuidancePostulates)
    (calculation :
      context.framework.TrajectoryExistenceUniquenessCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .configurationGuidance := by
  have postulatesClaim :=
    atomClaim context .guidancePostulates
      .configurationGuidancePostulates (by rfl) postulates
  have calculationClaim :=
    atomClaim context .trajectoryCalculation
      .trajectoryExistenceUniquenessCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom guidanceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGuidancePostulates, .supplyTrajectoryCalculation,
        .deriveDeterministicMotion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGuidancePostulates
        .guidancePostulates (by decide) postulatesClaim
    · exact certifyPremiseFreeStep context .supplyTrajectoryCalculation
        .trajectoryCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDeterministicMotion
        [.guidancePostulates, .trajectoryCalculation]
          .deterministicMotion (by decide)
      intro premises
      have postulatesFromPremises := atomOfPremise context
        [.guidancePostulates, .trajectoryCalculation] premises
          .guidancePostulates .configurationGuidancePostulates
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.guidancePostulates, .trajectoryCalculation] premises
          .trajectoryCalculation .trajectoryExistenceUniquenessCalculation
            (by simp) (by rfl)
      exact atomClaim context .deterministicMotion
        .deterministicContinuousMotion (by rfl)
        (context.framework
          |>.added_configuration_guidance_and_uniqueness_yield_deterministic_continuous_motion
            postulatesFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds guidanceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .configurationGuidance guidanceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem one_particle_examples_route_is_semantically_realized
    (context : SemanticContext T)
    (stationarySetup : context.framework.StationaryStateSetup)
    (stationaryCalculation : context.framework.StationaryStateCalculation)
    (slitSetup : context.framework.TwoSlitSetup)
    (slitCalculation : context.framework.TwoSlitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneParticleExamples := by
  have stationarySetupClaim :=
    atomClaim context .stationarySetup .stationaryStateSetup
      (by rfl) stationarySetup
  have stationaryCalculationClaim :=
    atomClaim context .stationaryCalculation .stationaryStateCalculation
      (by rfl) stationaryCalculation
  have slitSetupClaim :=
    atomClaim context .slitSetup .twoSlitSetup (by rfl) slitSetup
  have slitCalculationClaim :=
    atomClaim context .slitCalculation .twoSlitCalculation
      (by rfl) slitCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom examplesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStationarySetup, .supplyStationaryCalculation,
        .stateSlitSetup, .supplySlitCalculation,
        .deriveExamplesConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStationarySetup
        .stationarySetup (by decide) stationarySetupClaim
    · exact certifyPremiseFreeStep context .supplyStationaryCalculation
        .stationaryCalculation
          (by decide) stationaryCalculationClaim
    · exact certifyPremiseFreeStep context .stateSlitSetup .slitSetup
        (by decide) slitSetupClaim
    · exact certifyPremiseFreeStep context .supplySlitCalculation
        .slitCalculation (by decide) slitCalculationClaim
    · apply certifyPremiseAwareStep context .deriveExamplesConclusion
        [.stationarySetup, .stationaryCalculation,
          .slitSetup, .slitCalculation] .examplesConclusion (by decide)
      intro premises
      have stationarySetupFromPremises := atomOfPremise context
        [.stationarySetup, .stationaryCalculation,
          .slitSetup, .slitCalculation]
          premises .stationarySetup .stationaryStateSetup
            (by simp) (by rfl)
      have stationaryCalculationFromPremises := atomOfPremise context
        [.stationarySetup, .stationaryCalculation,
          .slitSetup, .slitCalculation]
          premises .stationaryCalculation .stationaryStateCalculation
            (by simp) (by rfl)
      have slitSetupFromPremises := atomOfPremise context
        [.stationarySetup, .stationaryCalculation,
          .slitSetup, .slitCalculation]
          premises .slitSetup .twoSlitSetup (by simp) (by rfl)
      have slitCalculationFromPremises := atomOfPremise context
        [.stationarySetup, .stationaryCalculation,
          .slitSetup, .slitCalculation]
          premises .slitCalculation .twoSlitCalculation
            (by simp) (by rfl)
      exact atomClaim context .examplesConclusion
        .oneParticleExampleConclusions (by rfl)
        (context.framework
          |>.stationary_and_two_slit_examples_separate_actual_motion_from_wave_effects
            stationarySetupFromPremises stationaryCalculationFromPremises
              slitSetupFromPremises slitCalculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds examplesRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .oneParticleExamples examplesRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem many_body_transitions_route_is_semantically_realized
    (context : SemanticContext T)
    (manyBodySetup : context.framework.ManyBodySetup)
    (manyBodyCalculation : context.framework.ManyBodyCalculation)
    (transitionSetup : context.framework.TransitionPacketSetup)
    (transitionCalculation : context.framework.TransitionPacketCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .manyBodyTransitions := by
  have manyBodySetupClaim :=
    atomClaim context .manyBodySetup .manyBodySetup (by rfl) manyBodySetup
  have manyBodyCalculationClaim :=
    atomClaim context .manyBodyCalculation .manyBodyCalculation
      (by rfl) manyBodyCalculation
  have transitionSetupClaim :=
    atomClaim context .transitionSetup .transitionPacketSetup
      (by rfl) transitionSetup
  have transitionCalculationClaim :=
    atomClaim context .transitionCalculation .transitionPacketCalculation
      (by rfl) transitionCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom manyBodyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateManyBodySetup, .supplyManyBodyCalculation,
        .deriveManyBodyNonlocality, .stateTransitionSetup,
        .supplyTransitionCalculation, .deriveTransitionConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateManyBodySetup
        .manyBodySetup
        (by decide) manyBodySetupClaim
    · exact certifyPremiseFreeStep context .supplyManyBodyCalculation
        .manyBodyCalculation
          (by decide) manyBodyCalculationClaim
    · apply certifyPremiseAwareStep context .deriveManyBodyNonlocality
        [.manyBodySetup, .manyBodyCalculation] .nonlocalManyBody
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.manyBodySetup, .manyBodyCalculation] premises
          .manyBodySetup .manyBodySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.manyBodySetup, .manyBodyCalculation] premises
          .manyBodyCalculation .manyBodyCalculation
            (by simp) (by rfl)
      exact atomClaim context .nonlocalManyBody
        .configurationSpaceNonlocality (by rfl)
        (calculationFromPremises setupFromPremises)
    · exact certifyPremiseFreeStep context .stateTransitionSetup
        .transitionSetup
        (by decide) transitionSetupClaim
    · exact certifyPremiseFreeStep context .supplyTransitionCalculation
        .transitionCalculation
          (by decide) transitionCalculationClaim
    · apply certifyPremiseAwareStep context .deriveTransitionConclusion
        [.transitionSetup, .transitionCalculation] .transitionConclusion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.transitionSetup, .transitionCalculation] premises
          .transitionSetup .transitionPacketSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.transitionSetup, .transitionCalculation] premises
          .transitionCalculation .transitionPacketCalculation
            (by simp) (by rfl)
      exact atomClaim context .transitionConclusion
        .correlatedQuantizedTransition (by rfl)
        (calculationFromPremises setupFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds manyBodyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .manyBodyTransitions manyBodyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem measurement_packets_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MeasurementPacketSetup)
    (calculation : context.framework.MeasurementPacketCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measurementPackets := by
  have setupClaim :=
    atomClaim context .measurementSetup .measurementPacketSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .measurementCalculation .measurementPacketCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom measurementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeasurementSetup, .supplyMeasurementCalculation,
        .deriveEffectiveCollapse]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMeasurementSetup
        .measurementSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMeasurementCalculation
        .measurementCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEffectiveCollapse
        [.measurementSetup, .measurementCalculation] .effectiveCollapse
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.measurementSetup, .measurementCalculation] premises
          .measurementSetup .measurementPacketSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.measurementSetup, .measurementCalculation] premises
          .measurementCalculation .measurementPacketCalculation
            (by simp) (by rfl)
      exact atomClaim context .effectiveCollapse
        .effectiveCollapseWithoutFundamentalCollapse (by rfl)
        (context.framework
          |>.nonoverlapping_apparatus_packets_and_actual_configuration_yield_effective_collapse
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds measurementRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .measurementPackets measurementRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem equilibrium_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EquivarianceSetup)
    (calculation : context.framework.EquivarianceCalculation)
    (assessment : context.framework.RelaxationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumStatistics := by
  have setupClaim :=
    atomClaim context .equilibriumSetup .equivarianceSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .equilibriumCalculation .equivarianceCalculation
      (by rfl) calculation
  have assessmentClaim :=
    atomClaim context .relaxationAssessment .relaxationAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom equilibriumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEquilibriumSetup, .supplyEquivarianceCalculation,
        .deriveEquilibriumPreservation, .stateRelaxationAssessment,
        .retainQualifiedRelaxation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEquilibriumSetup
        .equilibriumSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEquivarianceCalculation
        .equilibriumCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveEquilibriumPreservation
        [.equilibriumSetup, .equilibriumCalculation]
          .equilibriumPreserved (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.equilibriumSetup, .equilibriumCalculation] premises
          .equilibriumSetup .equivarianceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumSetup, .equilibriumCalculation] premises
          .equilibriumCalculation .equivarianceCalculation
            (by simp) (by rfl)
      exact atomClaim context .equilibriumPreserved
        .equilibriumPreservation (by rfl)
        ⟨context.framework.actual_configuration_transport_derives_later_density_agreement
          setupFromPremises calculationFromPremises,
          context.framework.actual_equivariance_uses_the_phase_gradient_guidance_flow
            setupFromPremises calculationFromPremises⟩
    · exact certifyPremiseFreeStep context .stateRelaxationAssessment
        .relaxationAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .retainQualifiedRelaxation
        [.equilibriumPreserved, .relaxationAssessment]
          .relaxationQualified (by decide)
      intro premises
      have preservedFromPremises := atomOfPremise context
        [.equilibriumPreserved, .relaxationAssessment] premises
          .equilibriumPreserved .equilibriumPreservation
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.equilibriumPreserved, .relaxationAssessment] premises
          .relaxationAssessment .relaxationAssessment
            (by simp) (by rfl)
      exact atomClaim context .relaxationQualified
        .qualifiedRelaxationClaim (by rfl)
        ⟨preservedFromPremises.1, assessmentFromPremises.1,
          assessmentFromPremises.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equilibriumRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .equilibriumStatistics equilibriumRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem contextual_observables_route_is_semantically_realized
    (context : SemanticContext T)
    (run : context.framework.StandardMomentumMeasurementRun)
    (calculation : context.framework.ContextualObservableCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contextualObservables := by
  have runClaim :=
    atomClaim context .momentumRun .standardMomentumMeasurementRun
      (by rfl) run
  have calculationClaim :=
    atomClaim context .contextualCalculation
      .contextualObservableCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom contextualRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMomentumRun, .supplyContextualCalculation,
        .deriveContextualConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMomentumRun .momentumRun
        (by decide) runClaim
    · exact certifyPremiseFreeStep context .supplyContextualCalculation
        .contextualCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveContextualConclusion
        [.momentumRun, .contextualCalculation] .contextualConclusion
          (by decide)
      intro premises
      have runFromPremises := atomOfPremise context
        [.momentumRun, .contextualCalculation] premises .momentumRun
          .standardMomentumMeasurementRun (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.momentumRun, .contextualCalculation] premises
          .contextualCalculation .contextualObservableCalculation
            (by simp) (by rfl)
      exact atomClaim context .contextualConclusion
        .contextualMomentumConclusion (by rfl)
        (context.framework
          |>.standard_momentum_observable_need_not_reveal_premeasurement_particle_momentum
            runFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds contextualRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .contextualObservables contextualRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem epr_nonlocality_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EPRSetup)
    (calculation : context.framework.EPRCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprNonlocality := by
  have setupClaim :=
    atomClaim context .eprSetup .eprSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .eprCalculation .eprCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom eprRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEprSetup, .supplyEprCalculation, .deriveEprConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEprSetup .eprSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEprCalculation
        .eprCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEprConclusion
        [.eprSetup, .eprCalculation] .eprConclusion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.eprSetup, .eprCalculation] premises .eprSetup
          .eprSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.eprSetup, .eprCalculation] premises .eprCalculation
          .eprCalculation (by simp) (by rfl)
      exact atomClaim context .eprConclusion
        .nonlocalInfluenceWithoutEquilibriumSignal (by rfl)
        (context.framework
          |>.epr_route_is_nonlocal_but_not_a_controllable_signal_in_quantum_equilibrium
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds eprRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .eprNonlocality eprRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem radiation_field_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RadiationFieldSetup)
    (calculation : context.framework.RadiationFieldCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .radiationField := by
  have setupClaim :=
    atomClaim context .radiationSetup .radiationFieldSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .radiationCalculation .radiationFieldCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom radiationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRadiationSetup, .supplyRadiationCalculation,
        .deriveRadiationConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRadiationSetup
        .radiationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRadiationCalculation
        .radiationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRadiationConclusion
        [.radiationSetup, .radiationCalculation] .radiationConclusion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.radiationSetup, .radiationCalculation] premises
          .radiationSetup .radiationFieldSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.radiationSetup, .radiationCalculation] premises
          .radiationCalculation .radiationFieldCalculation
            (by simp) (by rfl)
      exact atomClaim context .radiationConclusion .radiationQuantumConclusion
        (by rfl)
        (context.framework
          |>.field_configuration_and_superwave_extend_packet_logic_to_radiation_quanta
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds radiationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .radiationField radiationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem completion_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completionRoute))
    (completionSetup :
      context.framework.CompletionSetup context.observableSector)
    (branching : context.framework.PredictiveBranchingSetup)
    (determinate : context.framework.IndividualOutcomeDetermination)
    (scope : context.framework.PaperScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completionAndScope := by
  have completionSetupClaim :=
    atomClaim context .completionSetup .completionSetup
      (by rfl) completionSetup
  have branchingClaim :=
    atomClaim context .branchingSetup .predictiveBranchingSetup
      (by rfl) branching
  have determinateClaim :=
    atomClaim context .outcomeDetermination
      .individualOutcomeDetermination (by rfl) determinate
  have scopeClaim :=
    atomClaim context .scopeAssessment .paperScopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom completionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompletionSetup, .deriveCompletionConclusion,
        .stateBranchingSetup, .stateOutcomeDetermination,
        .deriveStatisticalDeterminism, .stateScopeAssessment,
        .retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCompletionSetup
        .completionSetup (by decide) completionSetupClaim
    · apply certifyPremiseAwareStep context .deriveCompletionConclusion
        [.completionSetup, .deterministicMotion] .completionConclusion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.completionSetup, .deterministicMotion] premises
          .completionSetup .completionSetup (by simp) (by rfl)
      have motionFromPremises := atomOfPremise context
        [.completionSetup, .deterministicMotion] premises
          .deterministicMotion .deterministicContinuousMotion
            (by simp) (by rfl)
      have deterministic :
          context.framework.selectedDynamics.ForwardDeterministic :=
        motionFromPremises.2.2.2.2.1
      have descriptiveCompletion :=
        context.framework
          |>.completion_setup_realizes_descriptive_completeness_transition
            context.observableSector setupFromPremises
      have quantumCompletion :=
        context.framework
          |>.paper_realizes_supplemented_deterministic_completion
            context.observableSector setupFromPremises deterministic
      exact atomClaim context .completionConclusion
        .supplementedDeterministicCompletion (by rfl)
        ⟨descriptiveCompletion, quantumCompletion⟩
    · exact certifyPremiseFreeStep context .stateBranchingSetup
        .branchingSetup (by decide) branchingClaim
    · exact certifyPremiseFreeStep context .stateOutcomeDetermination
        .outcomeDetermination (by decide) determinateClaim
    · apply certifyPremiseAwareStep context
        .deriveStatisticalDeterminism
        [.branchingSetup, .outcomeDetermination] .statisticalDeterminism
          (by decide)
      intro premises
      have branchingFromPremises := atomOfPremise context
        [.branchingSetup, .outcomeDetermination] premises
          .branchingSetup .predictiveBranchingSetup
            (by simp) (by rfl)
      have determinateFromPremises := atomOfPremise context
        [.branchingSetup, .outcomeDetermination] premises
          .outcomeDetermination .individualOutcomeDetermination
            (by simp) (by rfl)
      exact atomClaim context .statisticalDeterminism
        .probabilisticPredictionWithDeterminateOutcome (by rfl)
        (context.framework
          |>.probabilistic_predictions_coexist_with_a_determinate_individual_outcome
            branchingFromPremises determinateFromPremises)
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedScope
        [.scopeAssessment] .scopeConclusion
          (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment
          .paperScopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeConclusion .qualifiedEmpiricalScope
        (by rfl)
        (context.framework
          |>.empirical_equivalence_is_atomic_regime_scoped_and_short_distance_extensions_remain_speculative
            scopeFromPremises)
  exact
    certifyRoute context .completionAndScope completionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (polarSetup : context.framework.SchrodingerPolarSetup)
    (polarCalculation : context.framework.PolarDecompositionCalculation)
    (guidancePostulates :
      context.framework.ConfigurationGuidancePostulates)
    (trajectoryCalculation :
      context.framework.TrajectoryExistenceUniquenessCalculation)
    (stationarySetup : context.framework.StationaryStateSetup)
    (stationaryCalculation : context.framework.StationaryStateCalculation)
    (slitSetup : context.framework.TwoSlitSetup)
    (slitCalculation : context.framework.TwoSlitCalculation)
    (manyBodySetup : context.framework.ManyBodySetup)
    (manyBodyCalculation : context.framework.ManyBodyCalculation)
    (transitionSetup : context.framework.TransitionPacketSetup)
    (transitionCalculation : context.framework.TransitionPacketCalculation)
    (measurementSetup : context.framework.MeasurementPacketSetup)
    (measurementCalculation : context.framework.MeasurementPacketCalculation)
    (equilibriumSetup : context.framework.EquivarianceSetup)
    (equivarianceCalculation : context.framework.EquivarianceCalculation)
    (relaxationAssessment : context.framework.RelaxationAssessment)
    (momentumRun : context.framework.StandardMomentumMeasurementRun)
    (contextualCalculation :
      context.framework.ContextualObservableCalculation)
    (eprSetup : context.framework.EPRSetup)
    (eprCalculation : context.framework.EPRCalculation)
    (radiationSetup : context.framework.RadiationFieldSetup)
    (radiationCalculation : context.framework.RadiationFieldCalculation)
    (completionSetup :
      context.framework.CompletionSetup context.observableSector)
    (branching : context.framework.PredictiveBranchingSetup)
    (determinate : context.framework.IndividualOutcomeDetermination)
    (scope : context.framework.PaperScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have schrodingerCertificate :=
    schrodinger_decomposition_route_is_semantically_realized
      context polarSetup polarCalculation
  have guidanceCertificate :=
    configuration_guidance_route_is_semantically_realized
      context guidancePostulates trajectoryCalculation
  have examplesCertificate :=
    one_particle_examples_route_is_semantically_realized
      context stationarySetup stationaryCalculation slitSetup slitCalculation
  have manyBodyCertificate :=
    many_body_transitions_route_is_semantically_realized
      context manyBodySetup manyBodyCalculation transitionSetup
        transitionCalculation
  have measurementCertificate :=
    measurement_packets_route_is_semantically_realized
      context measurementSetup measurementCalculation
  have equilibriumCertificate :=
    equilibrium_statistics_route_is_semantically_realized
      context equilibriumSetup equivarianceCalculation relaxationAssessment
  have contextualCertificate :=
    contextual_observables_route_is_semantically_realized
      context momentumRun contextualCalculation
  have eprCertificate :=
    epr_nonlocality_route_is_semantically_realized
      context eprSetup eprCalculation
  have radiationCertificate :=
    radiation_field_route_is_semantically_realized
      context radiationSetup radiationCalculation
  have completionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.configurationGuidance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact guidanceCertificate
  have completionCertificate :=
    completion_and_scope_route_is_semantically_realized
      context completionDependencies completionSetup branching
        determinate scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.schrodingerDecomposition, .configurationGuidance,
      .oneParticleExamples, .manyBodyTransitions, .measurementPackets,
      .equilibriumStatistics, .contextualObservables, .eprNonlocality,
      .radiationField, .completionAndScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact schrodingerCertificate
  · exact guidanceCertificate
  · exact examplesCertificate
  · exact manyBodyCertificate
  · exact measurementCertificate
  · exact equilibriumCertificate
  · exact contextualCertificate
  · exact eprCertificate
  · exact radiationCertificate
  · exact completionCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Bohm1952
