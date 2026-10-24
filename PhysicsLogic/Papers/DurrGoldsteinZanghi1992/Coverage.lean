import PhysicsLogic.Papers.DurrGoldsteinZanghi1992
import PhysicsLogic.Papers.DurrGoldsteinZanghi1992.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Dürr-Goldstein-Zanghì 1992

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every declared route has a checked realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DurrGoldsteinZanghi1992

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : QuantumEquilibriumTypes) where
  framework : QuantumEquilibriumFramework T

namespace SemanticContext

variable {T : QuantumEquilibriumTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .guidedDynamicsSetup =>
      context.framework.GuidedDynamicsSetup
  | .guidanceLawCalculation =>
      context.framework.GuidanceLawCalculation
  | .guidedDynamicsResult =>
      context.framework.GuidedDynamicsResult
  | .initialQuantumEquilibriumDensity =>
      context.framework.InitialQuantumEquilibriumDensitySetup
  | .ensembleGuidanceContinuityCalculation =>
      context.framework.EnsembleGuidanceContinuityCalculation
  | .waveCurrentContinuityCalculation =>
      context.framework.WaveCurrentContinuityCalculation
  | .currentVelocitySubstitutionCalculation =>
      context.framework.CurrentVelocitySubstitutionCalculation
  | .commonGuidedContinuityCalculation =>
      context.framework.CommonGuidedContinuityCalculation
  | .equivarianceSetup =>
      context.framework.EquivarianceSetup
  | .equivarianceCalculation =>
      context.framework.EquivarianceCalculation
  | .establishedEquivariance =>
      context.framework.toGuidedDensityEquivarianceContext
        |>.EstablishedGuidedDensityEquivarianceAt
          context.framework.sharedGuidedDensityEquivarianceModel
  | .subsystemWaveSetup =>
      context.framework.SubsystemWaveSetup
  | .subsystemWaveCalculation =>
      context.framework.SubsystemWaveCalculation
  | .subsystemWaveResult =>
      context.framework.SubsystemWaveResult
  | .universalEquilibriumMeasure =>
      context.framework.universalQuantumEquilibriumMeasureAt
        context.framework.universalWave
        context.framework.selectedEnsemble
        context.framework.initialTime
  | .conditionalProbabilityCalculation =>
      context.framework.ConditionalProbabilityCalculation
  | .fundamentalConditionalProbability =>
      context.framework.FundamentalConditionalProbabilityResult
  | .equalTimeStatisticsSetup =>
      context.framework.EqualTimeStatisticsSetup
  | .simultaneousProductWave =>
      context.framework.simultaneousSubsystemsHaveProductEffectiveWaveAt
        context.framework.selectedEnsemble context.framework.subsystemWave
          context.framework.laterTime
  | .empiricalTestSetup => context.framework.EmpiricalTestSetup
  | .equalTimeIndependenceCalculation =>
      context.framework.EqualTimeIndependenceCalculation
  | .weakLawCalculation =>
      context.framework.WeakLawCalculation
  | .empiricalFrequencyCalculation =>
      context.framework.EmpiricalFrequencyCalculation
  | .equalTimeEmpiricalStatistics =>
      context.framework.EqualTimeEmpiricalStatisticsResult
  | .typicalitySetup =>
      context.framework.TypicalitySetup
  | .typicalityCalculation =>
      context.framework.TypicalityCalculation
  | .typicalityBridge =>
      context.framework.TypicalityBridge
  | .typicalSingleWorldStatistics =>
      context.framework.TypicalSingleWorldStatisticsResult
  | .timeCollectionSetup => context.framework.TimeCollectionSetup
  | .perTimeTypicalityInputs => context.framework.PerTimeTypicalityInputs
  | .timeCollectionResult => context.framework.TimeCollectionResult
  | .randomSystemSelection =>
      context.framework.randomSystemSelectionRecordedInEnvironment
        context.framework.selectedExperiment
          context.framework.environmentConfiguration
  | .randomSystemSetup =>
      context.framework.RandomSystemSetup
  | .randomSystemConditionalCalculation =>
      context.framework.RandomSystemConditionalCalculation
  | .selectedWaveNonrandom =>
      context.framework.selectedWaveIsNonrandomForExperiment
        context.framework.selectedExperiment context.framework.subsystemWave
  | .priorRecordsRetained =>
      context.framework.priorOutcomesRecordedBeforeLaterSelection
        context.framework.selectedExperiment context.framework.selectedRecord
  | .multitimeStatisticsCalculation =>
      context.framework.MultitimeStatisticsCalculation
  | .randomSystemMultitimeStatistics =>
      context.framework.RandomSystemMultitimeResult
  | .informationEnvironmentGrounded =>
      context.framework.informationAboutSystemGroundedInEnvironment
        context.framework.selectedSystem
        context.framework.environmentConfiguration
  | .absoluteUncertaintyBridge =>
      context.framework.AbsoluteUncertaintyBridge
  | .actualConfiguration =>
      ¬context.framework.actualConfigurationDoesNotExist
        context.framework.selectedSystem context.framework.laterTime
  | .absoluteUncertainty =>
      context.framework.AbsoluteUncertaintyResult
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedPaperConclusion =>
      context.framework.QualifiedPaperConclusion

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

theorem guided_dynamics_atom_retains_printed_bohmian_velocity
    (context : SemanticContext T)
    (result : context.interpretAtom .guidedDynamicsResult) :
    context.framework.GuidanceSourceFormulaAt := by
  change context.framework.GuidedDynamicsResult at result
  exact context.framework.guided_result_retains_actual_bohmian_velocity result

theorem subsystem_wave_atom_retains_actual_environment_conditional_wave
    (context : SemanticContext T)
    (result : context.interpretAtom .subsystemWaveResult) :
    context.framework.ConditionalWaveSourceFormulaAt := by
  change context.framework.SubsystemWaveResult at result
  exact context.framework
    |>.subsystem_result_retains_actual_environment_conditioned_wave result

theorem conditional_probability_atom_retains_normalized_born_distribution
    (context : SemanticContext T)
    (result : context.interpretAtom .fundamentalConditionalProbability) :
    context.framework.ConditionalProbabilitySourceFormulaAt /\
      context.framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt 0 +
        context.framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt 1 =
          1 := by
  change context.framework.FundamentalConditionalProbabilityResult at result
  exact ⟨context.framework
      |>.conditional_result_retains_normalized_born_probability result,
    context.framework.conditional_result_probabilities_sum_to_one result⟩

theorem qualified_conclusion_atom_retains_guidance_and_born_probability
    (context : SemanticContext T)
    (result : context.interpretAtom .qualifiedPaperConclusion) :
    context.framework.GuidanceSourceFormulaAt /\
      context.framework.ConditionalProbabilitySourceFormulaAt := by
  change context.framework.QualifiedPaperConclusion at result
  have retained := context.framework
    |>.qualified_conclusion_retains_actual_guidance_and_conditional_probability
      result
  exact ⟨retained.1, retained.2.1⟩

theorem time_collection_atom_retains_born_measure_and_distinct_time_bounds
    (context : SemanticContext T)
    (result : context.interpretAtom .timeCollectionResult) :
    context.framework.timeAgreement.initialLaw =
        context.framework.actualBornLawAt context.framework.universalWave context.framework.initialTime ∧
      context.framework.timeAgreement.JointFailureBound ∧
        context.framework.timeAgreement.MostTimesFailureBounds :=
  ⟨result.1.2.1, result.2.2.1, result.2.2.2⟩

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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputsAvailable

theorem guided_dynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GuidedDynamicsSetup)
    (calculation : context.framework.GuidanceLawCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .guidedDynamics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        guidedDynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGuidedSetup, .supplyGuidanceCalculation,
        .deriveGuidedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGuidedSetup
        .guidedSetup .guidedDynamicsSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyGuidanceCalculation
        .guidanceCalculation .guidanceLawCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveGuidedResult
        [.guidedSetup, .guidanceCalculation] .guidedResult
          .guidedDynamicsResult (by decide) (by rfl) fun premises =>
            context.framework
              |>.schrodinger_evolution_actual_configuration_and_symmetry_yield_guided_dynamics
                (atomOfPremise context premises .guidedSetup
                  .guidedDynamicsSetup (by simp) (by rfl))
                (atomOfPremise context premises .guidanceCalculation
                  .guidanceLawCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .guidedDynamics
      guidedDynamicsRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem density_equivariance_route_is_semantically_realized
    (context : SemanticContext T)
    (guidedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (initialAgreement :
      context.framework.InitialQuantumEquilibriumDensitySetup)
    (ensembleCalculation :
      context.framework.EnsembleGuidanceContinuityCalculation)
    (waveCalculation :
      context.framework.WaveCurrentContinuityCalculation)
    (substitutionCalculation :
      context.framework.CurrentVelocitySubstitutionCalculation)
    (commonCalculation :
      context.framework.CommonGuidedContinuityCalculation)
    (equivarianceCalculation :
      context.framework.EquivarianceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityEquivariance := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        equivarianceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInitialDensityAgreement,
        .supplyEnsembleContinuityCalculation,
        .supplyWaveCurrentContinuityCalculation,
        .supplyCurrentVelocitySubstitutionCalculation,
        .supplyCommonContinuityCalculation, .deriveEquivarianceSetup,
        .supplyEquivarianceCalculation, .deriveEquivarianceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateInitialDensityAgreement .initialDensityAgreement
          .initialQuantumEquilibriumDensity
            (by decide) (by rfl) initialAgreement
    · exact certifyPremiseFreeAtomStep context
        .supplyEnsembleContinuityCalculation
          .ensembleContinuityCalculation
            .ensembleGuidanceContinuityCalculation
              (by decide) (by rfl) ensembleCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyWaveCurrentContinuityCalculation
          .waveCurrentCalculation .waveCurrentContinuityCalculation
            (by decide) (by rfl) waveCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyCurrentVelocitySubstitutionCalculation
          .currentVelocitySubstitution
            .currentVelocitySubstitutionCalculation
              (by decide) (by rfl) substitutionCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyCommonContinuityCalculation
          .commonContinuityCalculation .commonGuidedContinuityCalculation
            (by decide) (by rfl) commonCalculation
    · exact certifyPremiseAwareStep context .deriveEquivarianceSetup
        [.guidedResult, .initialDensityAgreement,
          .ensembleContinuityCalculation, .waveCurrentCalculation,
          .currentVelocitySubstitution, .commonContinuityCalculation]
          .equivarianceSetup .equivarianceSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.guided_dynamics_and_continuity_calculations_yield_equivariance_setup
                  (atomOfPremise context premises .guidedResult
                    .guidedDynamicsResult (by simp) (by rfl))
                  (atomOfPremise context premises .initialDensityAgreement
                    .initialQuantumEquilibriumDensity (by simp) (by rfl))
                  (atomOfPremise context premises
                    .ensembleContinuityCalculation
                      .ensembleGuidanceContinuityCalculation
                        (by simp) (by rfl))
                  (atomOfPremise context premises .waveCurrentCalculation
                    .waveCurrentContinuityCalculation (by simp) (by rfl))
                  (atomOfPremise context premises
                    .currentVelocitySubstitution
                      .currentVelocitySubstitutionCalculation
                        (by simp) (by rfl))
                  (atomOfPremise context premises
                    .commonContinuityCalculation
                      .commonGuidedContinuityCalculation
                        (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyEquivarianceCalculation .equivarianceCalculation
          .equivarianceCalculation
            (by decide) (by rfl) equivarianceCalculation
    · exact certifyPremiseAwareStep context .deriveEquivarianceResult
        [.equivarianceSetup, .equivarianceCalculation]
          .equivarianceResult .establishedEquivariance
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.quantum_equilibrium_route_realizes_shared_guided_density_equivariance
                  (atomOfPremise context premises .equivarianceSetup
                    .equivarianceSetup (by simp) (by rfl))
                  (atomOfPremise context premises .equivarianceCalculation
                    .equivarianceCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equivarianceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.guidedDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact guidedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .densityEquivariance
        equivarianceRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem subsystem_wave_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SubsystemWaveSetup)
    (calculation : context.framework.SubsystemWaveCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .subsystemWave := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        subsystemWaveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSubsystemSetup, .supplySubsystemCalculation,
        .deriveSubsystemResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSubsystemSetup
        .subsystemSetup .subsystemWaveSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplySubsystemCalculation
        .subsystemCalculation .subsystemWaveCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveSubsystemResult
        [.subsystemSetup, .subsystemCalculation]
          .subsystemResult .subsystemWaveResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.branch_decomposition_and_actual_environment_yield_effective_and_conditional_wave
                  (atomOfPremise context premises .subsystemSetup
                    .subsystemWaveSetup (by simp) (by rfl))
                  (atomOfPremise context premises .subsystemCalculation
                    .subsystemWaveCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .subsystemWave
      subsystemWaveRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem conditional_probability_route_is_semantically_realized
    (context : SemanticContext T)
    (guidedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (equivarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityEquivariance)
    (subsystemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .subsystemWave)
    (universalMeasure :
      context.framework.universalQuantumEquilibriumMeasureAt
        context.framework.universalWave
        context.framework.selectedEnsemble
        context.framework.initialTime)
    (calculation :
      context.framework.ConditionalProbabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conditionalProbability := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        conditionalProbabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUniversalMeasure, .supplyConditionalCalculation,
        .deriveConditionalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateUniversalMeasure
        .universalMeasure .universalEquilibriumMeasure
          (by decide) (by rfl) universalMeasure
    · exact certifyPremiseFreeAtomStep context .supplyConditionalCalculation
        .conditionalCalculation .conditionalProbabilityCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveConditionalResult
        [.equivarianceResult, .subsystemResult, .universalMeasure,
          .conditionalCalculation] .conditionalResult
            .fundamentalConditionalProbability
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.universal_equivariance_and_conditional_wave_yield_fundamental_conditional_probability
                    (atomOfPremise context premises .equivarianceResult
                      .establishedEquivariance (by simp) (by rfl))
                    (atomOfPremise context premises .universalMeasure
                      .universalEquilibriumMeasure (by simp) (by rfl))
                    (atomOfPremise context premises .subsystemResult
                      .subsystemWaveResult (by simp) (by rfl))
                    (atomOfPremise context premises .conditionalCalculation
                      .conditionalProbabilityCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conditionalProbabilityRoute) := by
    rw [show routedArgument.routeDependencyIds conditionalProbabilityRoute =
      [.densityEquivariance, .subsystemWave, .guidedDynamics] by
        native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact equivarianceCertificate
    · exact subsystemCertificate
    · exact guidedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .conditionalProbability
        conditionalProbabilityRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem equal_time_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (guidedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (equivarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityEquivariance)
    (subsystemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .subsystemWave)
    (conditionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalProbability)
    (productWave :
      context.framework.simultaneousSubsystemsHaveProductEffectiveWaveAt
        context.framework.selectedEnsemble
        context.framework.subsystemWave context.framework.laterTime)
    (tests : context.framework.EmpiricalTestSetup)
    (independence :
      context.framework.EqualTimeIndependenceCalculation)
    (weakLaw :
      context.framework.WeakLawCalculation)
    (frequency : context.framework.EmpiricalFrequencyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equalTimeStatistics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        equalTimeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProductWave, .stateEmpiricalTests, .deriveEqualTimeSetup,
        .supplyIndependenceCalculation, .supplyWeakLaw,
        .supplyFrequencyCalculation,
        .deriveEqualTimeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateProductWave
        .productWave .simultaneousProductWave
          (by decide) (by rfl) productWave
    · exact certifyPremiseFreeAtomStep context .stateEmpiricalTests
        .empiricalTests .empiricalTestSetup (by decide) (by rfl) tests
    · exact certifyPremiseAwareStep context .deriveEqualTimeSetup
        [.conditionalResult, .productWave, .empiricalTests] .equalTimeSetup
          .equalTimeStatisticsSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.conditional_probability_and_product_wave_yield_equal_time_setup
                  (atomOfPremise context premises .conditionalResult
                    .fundamentalConditionalProbability (by simp) (by rfl))
                  (atomOfPremise context premises .productWave
                    .simultaneousProductWave (by simp) (by rfl))
                  (atomOfPremise context premises .empiricalTests
                    .empiricalTestSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyIndependenceCalculation .independenceCalculation
          .equalTimeIndependenceCalculation
            (by decide) (by rfl) independence
    · exact certifyPremiseFreeAtomStep context .supplyWeakLaw
        .weakLaw .weakLawCalculation (by decide) (by rfl) weakLaw
    · exact certifyPremiseFreeAtomStep context .supplyFrequencyCalculation
        .frequencyCalculation .empiricalFrequencyCalculation
          (by decide) (by rfl) frequency
    · exact certifyPremiseAwareStep context .deriveEqualTimeResult
        [.equalTimeSetup, .independenceCalculation,
          .weakLaw, .frequencyCalculation]
          .equalTimeResult .equalTimeEmpiricalStatistics
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.product_effective_wave_and_conditional_formula_yield_conditioned_agreement_bounds
                  (atomOfPremise context premises .equalTimeSetup
                    .equalTimeStatisticsSetup (by simp) (by rfl))
                  (atomOfPremise context premises .independenceCalculation
                    .equalTimeIndependenceCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .weakLaw
                    .weakLawCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .frequencyCalculation
                    .empiricalFrequencyCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equalTimeRoute) := by
    rw [show routedArgument.routeDependencyIds equalTimeRoute =
      [.conditionalProbability, .densityEquivariance, .subsystemWave,
        .guidedDynamics] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact conditionalCertificate
    · exact equivarianceCertificate
    · exact subsystemCertificate
    · exact guidedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .equalTimeStatistics
        equalTimeRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem typical_single_world_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (guidedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (equivarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityEquivariance)
    (subsystemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .subsystemWave)
    (conditionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalProbability)
    (equalTimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equalTimeStatistics)
    (setup : context.framework.TypicalitySetup)
    (calculation : context.framework.TypicalityCalculation)
    (bridge : context.framework.TypicalityBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .typicalSingleWorldStatistics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        typicalityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTypicalitySetup, .supplyTypicalityCalculation,
        .stateTypicalityBridge, .deriveTypicalityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTypicalitySetup
        .typicalitySetup .typicalitySetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyTypicalityCalculation .typicalityCalculation
          .typicalityCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .stateTypicalityBridge
        .typicalityBridge .typicalityBridge (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveTypicalityResult
        [.equalTimeResult, .typicalitySetup,
          .typicalityCalculation, .typicalityBridge]
          .typicalityResult .typicalSingleWorldStatistics
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.quantum_equilibrium_typicality_places_empirical_statistics_in_one_universe
                  (atomOfPremise context premises .typicalitySetup
                    .typicalitySetup (by simp) (by rfl))
                  (atomOfPremise context premises .equalTimeResult
                    .equalTimeEmpiricalStatistics (by simp) (by rfl))
                  (atomOfPremise context premises .typicalityCalculation
                    .typicalityCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .typicalityBridge
                    .typicalityBridge (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds typicalityRoute) := by
    rw [show routedArgument.routeDependencyIds typicalityRoute =
      [.equalTimeStatistics, .conditionalProbability,
        .densityEquivariance, .subsystemWave, .guidedDynamics] by
          native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact equalTimeCertificate
    · exact conditionalCertificate
    · exact equivarianceCertificate
    · exact subsystemCertificate
    · exact guidedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom
        .typicalSingleWorldStatistics typicalityRoute
          (by rfl) (by decide) dependencies stepsSound
            (by rfl) (by rfl) (by rfl)

theorem common_measure_time_collection_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.TimeCollectionSetup)
    (inputs : context.framework.PerTimeTypicalityInputs) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .commonMeasureTimeCollection := by
  have stepsSound : argument.StepsSound context.interpretAtom timeCollectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTimeCollectionSetup, .supplyPerTimeInputs, .deriveTimeCollectionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTimeCollectionSetup
        .timeCollectionSetup .timeCollectionSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyPerTimeInputs
        .perTimeInputs .perTimeTypicalityInputs (by decide) (by rfl) inputs
    · exact certifyPremiseAwareStep context .deriveTimeCollectionResult
        [.timeCollectionSetup, .perTimeInputs] .timeCollectionResult .timeCollectionResult
        (by decide) (by rfl) fun premises =>
          context.framework.one_initial_born_measure_controls_joint_and_most_selected_times
            (atomOfPremise context premises .timeCollectionSetup .timeCollectionSetup
              (by simp) (by rfl))
            (atomOfPremise context premises .perTimeInputs .perTimeTypicalityInputs
              (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds timeCollectionRoute) := by
    rw [show routedArgument.routeDependencyIds timeCollectionRoute = [] by native_decide]
    intro routeId member
    simp at member
  exact RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .commonMeasureTimeCollection timeCollectionRoute
      (by rfl) (by decide) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem random_system_multitime_route_is_semantically_realized
    (context : SemanticContext T)
    (guidedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (equivarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityEquivariance)
    (subsystemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .subsystemWave)
    (conditionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalProbability)
    (selection :
      context.framework.randomSystemSelectionRecordedInEnvironment
        context.framework.selectedExperiment
        context.framework.environmentConfiguration)
    (randomCalculation :
      context.framework.RandomSystemConditionalCalculation)
    (selectedWave :
      context.framework.selectedWaveIsNonrandomForExperiment
        context.framework.selectedExperiment context.framework.subsystemWave)
    (records :
      context.framework.priorOutcomesRecordedBeforeLaterSelection
        context.framework.selectedExperiment context.framework.selectedRecord)
    (multitimeCalculation :
      context.framework.MultitimeStatisticsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .randomSystemMultitime := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        randomSystemRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRandomSelection, .deriveRandomSetup,
        .supplyRandomCalculation, .stateSelectedWave,
        .statePriorRecords, .supplyMultitimeCalculation,
        .deriveMultitimeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRandomSelection
        .randomSelection .randomSystemSelection
          (by decide) (by rfl) selection
    · exact certifyPremiseAwareStep context .deriveRandomSetup
        [.conditionalResult, .randomSelection] .randomSetup
          .randomSystemSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.conditional_probability_and_recorded_selection_yield_random_system_setup
                  (atomOfPremise context premises .conditionalResult
                    .fundamentalConditionalProbability (by simp) (by rfl))
                  (atomOfPremise context premises .randomSelection
                    .randomSystemSelection (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyRandomCalculation
        .randomCalculation .randomSystemConditionalCalculation
          (by decide) (by rfl) randomCalculation
    · exact certifyPremiseFreeAtomStep context .stateSelectedWave
        .selectedWave .selectedWaveNonrandom
          (by decide) (by rfl) selectedWave
    · exact certifyPremiseFreeAtomStep context .statePriorRecords
        .priorRecords .priorRecordsRetained
          (by decide) (by rfl) records
    · exact certifyPremiseFreeAtomStep context .supplyMultitimeCalculation
        .multitimeCalculation .multitimeStatisticsCalculation
          (by decide) (by rfl) multitimeCalculation
    · exact certifyPremiseAwareStep context .deriveMultitimeResult
        [.randomSetup, .randomCalculation, .selectedWave,
          .priorRecords, .multitimeCalculation]
          .multitimeResult .randomSystemMultitimeStatistics
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.environment_recorded_selection_and_retained_records_yield_multitime_quantum_statistics
                  (atomOfPremise context premises .randomSetup
                    .randomSystemSetup (by simp) (by rfl))
                  (atomOfPremise context premises .randomCalculation
                    .randomSystemConditionalCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .selectedWave
                    .selectedWaveNonrandom (by simp) (by rfl))
                  (atomOfPremise context premises .priorRecords
                    .priorRecordsRetained (by simp) (by rfl))
                  (atomOfPremise context premises .multitimeCalculation
                    .multitimeStatisticsCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds randomSystemRoute) := by
    rw [show routedArgument.routeDependencyIds randomSystemRoute =
      [.conditionalProbability, .densityEquivariance, .subsystemWave,
        .guidedDynamics] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact conditionalCertificate
    · exact equivarianceCertificate
    · exact subsystemCertificate
    · exact guidedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .randomSystemMultitime
        randomSystemRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem absolute_uncertainty_route_is_semantically_realized
    (context : SemanticContext T)
    (guidedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (equivarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityEquivariance)
    (subsystemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .subsystemWave)
    (conditionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalProbability)
    (grounding :
      context.framework.informationAboutSystemGroundedInEnvironment
        context.framework.selectedSystem
        context.framework.environmentConfiguration)
    (bridge : context.framework.AbsoluteUncertaintyBridge)
    (actualConfiguration :
      ¬context.framework.actualConfigurationDoesNotExist
        context.framework.selectedSystem context.framework.laterTime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .absoluteUncertainty := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        absoluteUncertaintyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInformationGrounding, .stateUncertaintyBridge,
        .stateActualConfiguration, .deriveUncertaintyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateInformationGrounding .informationGrounding
          .informationEnvironmentGrounded
            (by decide) (by rfl) grounding
    · exact certifyPremiseFreeAtomStep context .stateUncertaintyBridge
        .uncertaintyBridge .absoluteUncertaintyBridge
          (by decide) (by rfl) bridge
    · exact certifyPremiseFreeAtomStep context .stateActualConfiguration
        .actualConfiguration .actualConfiguration
          (by decide) (by rfl) actualConfiguration
    · exact certifyPremiseAwareStep context .deriveUncertaintyResult
        [.conditionalResult, .informationGrounding,
          .uncertaintyBridge, .actualConfiguration]
          .uncertaintyResult .absoluteUncertainty
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.conditional_independence_and_environmental_grounding_yield_absolute_uncertainty
                  (atomOfPremise context premises .conditionalResult
                    .fundamentalConditionalProbability (by simp) (by rfl))
                  (atomOfPremise context premises .informationGrounding
                    .informationEnvironmentGrounded (by simp) (by rfl))
                  (atomOfPremise context premises .uncertaintyBridge
                    .absoluteUncertaintyBridge (by simp) (by rfl))
                  (atomOfPremise context premises .actualConfiguration
                    .actualConfiguration (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds absoluteUncertaintyRoute) := by
    rw [show routedArgument.routeDependencyIds absoluteUncertaintyRoute =
      [.conditionalProbability, .densityEquivariance, .subsystemWave,
        .guidedDynamics] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact conditionalCertificate
    · exact equivarianceCertificate
    · exact subsystemCertificate
    · exact guidedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .absoluteUncertainty
        absoluteUncertaintyRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem paper_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (guidedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (equivarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityEquivariance)
    (subsystemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .subsystemWave)
    (conditionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalProbability)
    (equalTimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equalTimeStatistics)
    (typicalityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .typicalSingleWorldStatistics)
    (multitimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomSystemMultitime)
    (uncertaintyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .absoluteUncertainty)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paperScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScope, .assembleQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScope
        .scope .scopeAssessment (by decide) (by rfl) scope
    · exact certifyPremiseAwareStep context .assembleQualifiedConclusion
        [.guidedResult, .equivarianceResult, .conditionalResult,
          .equalTimeResult, .typicalityResult, .multitimeResult,
          .uncertaintyResult, .scope] .qualifiedConclusion
            .qualifiedPaperConclusion
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.paper_conclusion_retains_dynamics_statistics_uncertainty_and_scope
                    (atomOfPremise context premises .guidedResult
                      .guidedDynamicsResult (by simp) (by rfl))
                    (atomOfPremise context premises .equivarianceResult
                      .establishedEquivariance (by simp) (by rfl))
                    (atomOfPremise context premises .conditionalResult
                      .fundamentalConditionalProbability (by simp) (by rfl))
                    (atomOfPremise context premises .equalTimeResult
                      .equalTimeEmpiricalStatistics (by simp) (by rfl))
                    (atomOfPremise context premises .typicalityResult
                      .typicalSingleWorldStatistics (by simp) (by rfl))
                    (atomOfPremise context premises .multitimeResult
                      .randomSystemMultitimeStatistics (by simp) (by rfl))
                    (atomOfPremise context premises .uncertaintyResult
                      .absoluteUncertainty (by simp) (by rfl))
                    (atomOfPremise context premises .scope
                      .scopeAssessment (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    rw [show routedArgument.routeDependencyIds scopeRoute =
      [.guidedDynamics, .densityEquivariance,
        .conditionalProbability, .equalTimeStatistics,
        .typicalSingleWorldStatistics, .randomSystemMultitime,
        .absoluteUncertainty, .subsystemWave] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact guidedCertificate
    · exact equivarianceCertificate
    · exact conditionalCertificate
    · exact equalTimeCertificate
    · exact typicalityCertificate
    · exact multitimeCertificate
    · exact uncertaintyCertificate
    · exact subsystemCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .paperScope scopeRoute
        (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (guided :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .guidedDynamics)
    (equivariance :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityEquivariance)
    (subsystem :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .subsystemWave)
    (conditional :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalProbability)
    (equalTime :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equalTimeStatistics)
    (typicality :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .typicalSingleWorldStatistics)
    (timeCollection :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .commonMeasureTimeCollection)
    (multitime :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomSystemMultitime)
    (uncertainty :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .absoluteUncertainty)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .paperScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.DurrGoldsteinZanghi1992
