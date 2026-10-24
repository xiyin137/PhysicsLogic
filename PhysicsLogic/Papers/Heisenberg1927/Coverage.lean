import PhysicsLogic.Papers.Heisenberg1927
import PhysicsLogic.Papers.Heisenberg1927.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Heisenberg 1927

Every source-map atom receives proposition-valued paper-local semantics and
every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Heisenberg1927

open PhysicsLogic.Logic

structure SemanticContext (T : HeisenbergTypes) where
  framework : HeisenbergFramework T

namespace SemanticContext

variable {T : HeisenbergTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .gammaMicroscopeSetup =>
      context.framework.GammaMicroscopeSetup
  | .correctedGammaMicroscopeMechanism =>
      context.framework.CorrectedGammaMicroscopeMechanism
  | .gammaMicroscopeCalculation =>
      context.framework.GammaMicroscopeCalculation
  | .measurementDisturbance =>
      context.framework.stateChangeMeasurementContext.DisturbsAt
        context.framework.gammaProcedure context.framework.electronSystem
          context.framework.quantumRegime
  | .operationalUncertainty =>
      context.framework.EstablishedOperationalUncertainty
  | .operationalKinematicsSetup =>
      context.framework.OperationalKinematicsSetup
  | .operationalKinematicsCalculation =>
      context.framework.OperationalKinematicsCalculation
  | .operationalKinematicsResult =>
      context.framework.EstablishedOperationalKinematics
  | .energyTimeSetup =>
      context.framework.EnergyTimeMeasurementSetup
  | .energyTimeCalculation =>
      context.framework.EnergyTimeMeasurementCalculation
  | .energyTimeResult =>
      context.framework.EstablishedEnergyTimeMeasurement
  | .selectedGaussianSetup =>
      context.framework.SelectedGaussianSetup
  | .selectedGaussianCalculation =>
      context.framework.SelectedGaussianTransformCalculation
  | .selectedGaussianRelation =>
      context.framework.EstablishedSelectedGaussianRelation
  | .equationsThreeThroughSixGaussianFormula =>
      context.framework.EquationsThreeThroughSixGaussianFormulaAt
  | .experimentalValueContextSetup =>
      context.framework.ExperimentalValueContextSetup
  | .experimentalValueContextCalculation =>
      context.framework.ExperimentalValueContextCalculation
  | .experimentalValueContextResult =>
      context.framework.EstablishedExperimentalValueContext
  | .sequentialTransitionSetup =>
      context.framework.SequentialTransitionSetup
  | .sequentialTransitionCalculation =>
      context.framework.SequentialTransitionCalculation
  | .sequentialTransitionResult =>
      context.framework.EstablishedSequentialTransition
  | .operationalGaussianRoleAssessment =>
      context.framework.OperationalGaussianRoleAssessment
  | .operationalGaussianRoleDistinction =>
      context.framework.EstablishedOperationalGaussianRoleDistinction
  | .highExcitationSetup =>
      context.framework.HighExcitationClassicalLimitSetup
  | .highExcitationAssessment =>
      context.framework.HighExcitationClassicalLimitAssessment
  | .highExcitationResult =>
      context.framework.EstablishedHighExcitationClassicalLimit
  | .repeatedObservationSetup =>
      context.framework.RepeatedObservationSetup
  | .repeatedObservationCalculation =>
      context.framework.RepeatedObservationCalculation
  | .trajectoryLimit =>
      context.framework.EstablishedRepeatedObservationTrajectoryLimit
  | .freePacketSetup =>
      context.framework.FreePacketSpreadingSetup
  | .freePacketCalculation =>
      context.framework.FreePacketSpreadingCalculation
  | .freePacketResult =>
      context.framework.EstablishedFreePacketSpreading
  | .gratingSetup =>
      context.framework.GratingClassicalitySetup
  | .gratingCalculation =>
      context.framework.GratingClassicalityCalculation
  | .gratingResult =>
      context.framework.EstablishedGratingClassicality
  | .jumpTimeSetup =>
      context.framework.JumpTimeResolutionSetup
  | .jumpTimeCalculation =>
      context.framework.JumpTimeResolutionCalculation
  | .jumpTimeResult =>
      context.framework.EstablishedJumpTimeResolution
  | .causalInterpretationSetup =>
      context.framework.CausalInterpretationSetup
  | .causalInterpretationAssessment =>
      context.framework.CausalInterpretationAssessment
  | .causalObservationInterpretation =>
      context.framework.EstablishedCausalObservationInterpretation
  | .scopeAndAddendumSetup =>
      context.framework.ScopeAndAddendumSetup
  | .scopeAndAddendumAssessment =>
      context.framework.ScopeAndAddendumAssessment
  | .qualifiedScopeAndAddendum =>
      context.framework.EstablishedQualifiedScopeAndAddendum
  | .resonanceSetup =>
      context.framework.ResonanceFluorescenceSetup
  | .resonanceCalculation =>
      context.framework.ResonanceFluorescenceCalculation
  | .qualifiedResonanceResult =>
      context.framework.EstablishedQualifiedResonanceFluorescence
  | .weakQuantizationSetup =>
      context.framework.WeakQuantizationSetup
  | .weakQuantizationCalculation =>
      context.framework.WeakQuantizationCalculation
  | .weakQuantizationResult =>
      context.framework.EstablishedWeakQuantization
  | .coupledRotorSetup =>
      context.framework.CoupledRotorSetup
  | .coupledRotorCalculation =>
      context.framework.CoupledRotorCalculation
  | .coupledRotorResult =>
      context.framework.EstablishedCoupledRotorDistinction
  | .completePaperResult =>
      context.framework.CompletePaperResult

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
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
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

theorem operational_microscope_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GammaMicroscopeSetup)
    (correction : context.framework.CorrectedGammaMicroscopeMechanism)
    (calculation : context.framework.GammaMicroscopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalMicroscope := by
  have setupClaim :=
    atomClaim context .microscopeSetup .gammaMicroscopeSetup
      (by rfl) setup
  have correctionClaim :=
    atomClaim context .microscopeCorrection
      .correctedGammaMicroscopeMechanism
      (by rfl) correction
  have calculationClaim :=
    atomClaim context .microscopeCalculation .gammaMicroscopeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom operationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMicroscopeSetup, .stateMicroscopeCorrection,
        .supplyMicroscopeCalculation, .realizeMeasurementDisturbance,
        .deriveOperationalUncertainty]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMicroscopeSetup
        .microscopeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateMicroscopeCorrection
        .microscopeCorrection (by decide) correctionClaim
    · exact certifyPremiseFreeStep context .supplyMicroscopeCalculation
        .microscopeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .realizeMeasurementDisturbance
        [.microscopeSetup] .disturbance (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.microscopeSetup] premises
          .microscopeSetup .gammaMicroscopeSetup (by simp) (by rfl)
      exact
        atomClaim context .disturbance .measurementDisturbance
          (by rfl)
          (context.framework
            |>.gamma_microscope_realizes_measurement_disturbance
              selectedSetup.2.1)
    · apply certifyPremiseAwareStep context .deriveOperationalUncertainty
        [.microscopeSetup, .microscopeCorrection,
          .microscopeCalculation, .disturbance]
        .operationalResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.microscopeSetup, .microscopeCorrection,
            .microscopeCalculation, .disturbance]
          premises .microscopeSetup .gammaMicroscopeSetup
            (by simp) (by rfl)
      have selectedCorrection :=
        atomOfPremise context
          [.microscopeSetup, .microscopeCorrection,
            .microscopeCalculation, .disturbance]
          premises .microscopeCorrection .correctedGammaMicroscopeMechanism
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.microscopeSetup, .microscopeCorrection,
            .microscopeCalculation, .disturbance]
          premises .microscopeCalculation .gammaMicroscopeCalculation
            (by simp) (by rfl)
      have selectedDisturbance :=
        atomOfPremise context
          [.microscopeSetup, .microscopeCorrection,
            .microscopeCalculation, .disturbance]
          premises .disturbance .measurementDisturbance
            (by simp) (by rfl)
      exact
        atomClaim context .operationalResult .operationalUncertainty
          (by rfl)
          (context.framework
            |>.microscope_inputs_and_disturbance_establish_operational_uncertainty
              selectedSetup selectedCorrection selectedCalculation
                selectedDisturbance)
  exact
    certifyRoute context .operationalMicroscope operationalRoute (by rfl)
      (by
        change routedArgument.RoutesSemanticallyCertified
          context.interpretAtom []
        intro routeId routeMem
        simp at routeMem)
      stepsSound
        (by rfl) (by rfl) (by rfl)

theorem operational_kinematics_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.OperationalKinematicsSetup)
    (calculation : context.framework.OperationalKinematicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalKinematics := by
  have setupClaim :=
    atomClaim context .operationalKinematicsSetup
      .operationalKinematicsSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .operationalKinematicsCalculation
      .operationalKinematicsCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        operationalKinematicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOperationalKinematicsSetup, .calculateOperationalKinematics,
        .deriveOperationalKinematics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateOperationalKinematicsSetup
          .operationalKinematicsSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculateOperationalKinematics
          .operationalKinematicsCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveOperationalKinematics
        [.operationalKinematicsSetup, .operationalKinematicsCalculation]
        .operationalKinematicsResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.operationalKinematicsSetup, .operationalKinematicsCalculation]
          premises .operationalKinematicsSetup .operationalKinematicsSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.operationalKinematicsSetup, .operationalKinematicsCalculation]
          premises .operationalKinematicsCalculation
            .operationalKinematicsCalculation (by simp) (by rfl)
      exact
        atomClaim context .operationalKinematicsResult
          .operationalKinematicsResult (by rfl)
          (context.framework
            |>.specified_position_and_velocity_procedures_establish_qualified_kinematics
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .operationalKinematics operationalKinematicsRoute
      (by rfl)
      (by
        change routedArgument.RoutesSemanticallyCertified
          context.interpretAtom []
        intro routeId routeMem
        simp at routeMem)
      stepsSound
        (by rfl) (by rfl) (by rfl)

theorem energy_time_measurement_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EnergyTimeMeasurementSetup)
    (calculation : context.framework.EnergyTimeMeasurementCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .energyTimeMeasurement := by
  have setupClaim :=
    atomClaim context .energyTimeSetup .energyTimeSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .energyTimeCalculation .energyTimeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom energyTimeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEnergyTimeSetup, .calculateEnergyTime, .deriveEnergyTime]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEnergyTimeSetup
        .energyTimeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateEnergyTime
        .energyTimeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEnergyTime
        [.energyTimeSetup, .energyTimeCalculation]
        .energyTimeResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.energyTimeSetup, .energyTimeCalculation]
          premises .energyTimeSetup .energyTimeSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.energyTimeSetup, .energyTimeCalculation]
          premises .energyTimeCalculation .energyTimeCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .energyTimeResult .energyTimeResult
          (by rfl)
          (context.framework
            |>.energy_procedures_and_diffraction_establish_energy_time_resolution
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .energyTimeMeasurement energyTimeRoute (by rfl)
      (by
        change routedArgument.RoutesSemanticallyCertified
          context.interpretAtom []
        intro routeId routeMem
        simp at routeMem)
      stepsSound (by rfl) (by rfl) (by rfl)

theorem selected_gaussian_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SelectedGaussianSetup)
    (calculation :
      context.framework.SelectedGaussianTransformCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selectedGaussian := by
  have setupClaim :=
    atomClaim context .gaussianSetup .selectedGaussianSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .gaussianCalculation .selectedGaussianCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom gaussianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGaussianSetup, .supplyGaussianCalculation,
        .deriveGaussianRelation, .retainGaussianFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGaussianSetup
        .gaussianSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyGaussianCalculation
        .gaussianCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGaussianRelation
        [.gaussianSetup, .gaussianCalculation]
        .gaussianResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.gaussianSetup, .gaussianCalculation]
          premises .gaussianSetup .selectedGaussianSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.gaussianSetup, .gaussianCalculation]
          premises .gaussianCalculation .selectedGaussianCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .gaussianResult .selectedGaussianRelation
          (by rfl)
          (context.framework
            |>.jordan_transform_establishes_selected_gaussian_relation
              selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context .retainGaussianFormula
        [.gaussianResult] .gaussianFormula (by decide)
      intro premises
      have selectedResult :=
        atomOfPremise context [.gaussianResult] premises
          .gaussianResult .selectedGaussianRelation
            (by simp) (by rfl)
      exact
        atomClaim context .gaussianFormula
          .equationsThreeThroughSixGaussianFormula
          (by rfl)
          (context.framework
            |>.selected_gaussian_relation_retains_equations_three_through_six
              selectedResult)
  exact
    certifyRoute context .selectedGaussian gaussianRoute (by rfl)
      (by
        change routedArgument.RoutesSemanticallyCertified
          context.interpretAtom []
        intro routeId routeMem
        simp at routeMem)
      stepsSound (by rfl) (by rfl) (by rfl)

theorem experimental_value_context_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentalValueContextSetup)
    (calculation : context.framework.ExperimentalValueContextCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalValueContext := by
  have setupClaim :=
    atomClaim context .experimentalValueContextSetup
      .experimentalValueContextSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .experimentalValueContextCalculation
      .experimentalValueContextCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        experimentalValueContextRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExperimentalValueContextSetup,
        .calculateExperimentalValueContext,
        .deriveExperimentalValueContext]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateExperimentalValueContextSetup
          .experimentalValueContextSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculateExperimentalValueContext
          .experimentalValueContextCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveExperimentalValueContext
        [.experimentalValueContextSetup,
          .experimentalValueContextCalculation]
        .experimentalValueContextResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.experimentalValueContextSetup,
            .experimentalValueContextCalculation]
          premises .experimentalValueContextSetup
            .experimentalValueContextSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.experimentalValueContextSetup,
            .experimentalValueContextCalculation]
          premises .experimentalValueContextCalculation
            .experimentalValueContextCalculation (by simp) (by rfl)
      exact
        atomClaim context .experimentalValueContextResult
          .experimentalValueContextResult (by rfl)
          (context.framework
            |>.selected_experimental_partition_controls_exact_or_statistical_relation
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .experimentalValueContext
      experimentalValueContextRoute (by rfl)
      (by
        change routedArgument.RoutesSemanticallyCertified
          context.interpretAtom []
        intro routeId routeMem
        simp at routeMem)
      stepsSound
        (by rfl) (by rfl) (by rfl)

theorem sequential_transition_route_is_semantically_realized
    (context : SemanticContext T)
    (valueContextCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalValueContext)
    (setup : context.framework.SequentialTransitionSetup)
    (calculation : context.framework.SequentialTransitionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sequentialTransition := by
  have setupClaim :=
    atomClaim context .sequentialTransitionSetup .sequentialTransitionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .sequentialTransitionCalculation
      .sequentialTransitionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        sequentialTransitionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSequentialTransitionSetup, .calculateSequentialTransition,
        .deriveSequentialTransition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateSequentialTransitionSetup
          .sequentialTransitionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateSequentialTransition
        .sequentialTransitionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSequentialTransition
        [.experimentalValueContextResult, .sequentialTransitionSetup,
          .sequentialTransitionCalculation]
        .sequentialTransitionResult (by decide)
      intro premises
      have selectedValueContext :=
        atomOfPremise context
          [.experimentalValueContextResult, .sequentialTransitionSetup,
            .sequentialTransitionCalculation]
          premises .experimentalValueContextResult
            .experimentalValueContextResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.experimentalValueContextResult, .sequentialTransitionSetup,
            .sequentialTransitionCalculation]
          premises .sequentialTransitionSetup .sequentialTransitionSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.experimentalValueContextResult, .sequentialTransitionSetup,
            .sequentialTransitionCalculation]
          premises .sequentialTransitionCalculation
            .sequentialTransitionCalculation (by simp) (by rfl)
      exact
        atomClaim context .sequentialTransitionResult
          .sequentialTransitionResult (by rfl)
          (context.framework
            |>.coherent_and_intermediately_measured_transition_sequences_remain_distinct
              selectedValueContext selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sequentialTransitionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.experimentalValueContext]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact valueContextCertificate
  exact
    certifyRoute context .sequentialTransition
      sequentialTransitionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem operational_gaussian_distinction_route_is_semantically_realized
    (context : SemanticContext T)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (gaussianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selectedGaussian)
    (assessment : context.framework.OperationalGaussianRoleAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalGaussianDistinction := by
  have assessmentClaim :=
    atomClaim context .roleAssessment .operationalGaussianRoleAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        roleDistinctionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRoleAssessment, .deriveRoleDistinction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyRoleAssessment
        .roleAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveRoleDistinction
        [.operationalResult, .gaussianResult, .roleAssessment]
        .roleDistinction (by decide)
      intro premises
      have selectedOperational :=
        atomOfPremise context
          [.operationalResult, .gaussianResult, .roleAssessment]
          premises .operationalResult .operationalUncertainty
            (by simp) (by rfl)
      have selectedGaussian :=
        atomOfPremise context
          [.operationalResult, .gaussianResult, .roleAssessment]
          premises .gaussianResult .selectedGaussianRelation
            (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremise context
          [.operationalResult, .gaussianResult, .roleAssessment]
          premises .roleAssessment .operationalGaussianRoleAssessment
            (by simp) (by rfl)
      exact
        atomClaim context .roleDistinction
          .operationalGaussianRoleDistinction (by rfl)
          (context.framework
            |>.operational_and_gaussian_routes_establish_role_distinction
              selectedOperational selectedGaussian selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds roleDistinctionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.operationalMicroscope, .selectedGaussian]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact operationalCertificate
    · exact gaussianCertificate
  exact
    certifyRoute context .operationalGaussianDistinction
      roleDistinctionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem high_excitation_classical_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HighExcitationClassicalLimitSetup)
    (assessment : context.framework.HighExcitationClassicalLimitAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .highExcitationClassicalLimit := by
  have setupClaim :=
    atomClaim context .highExcitationSetup .highExcitationSetup
      (by rfl) setup
  have assessmentClaim :=
    atomClaim context .highExcitationAssessment .highExcitationAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom highExcitationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHighExcitationSetup, .assessHighExcitation,
        .deriveHighExcitationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHighExcitationSetup
        .highExcitationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessHighExcitation
        .highExcitationAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveHighExcitationResult
        [.highExcitationSetup, .highExcitationAssessment]
        .highExcitationResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.highExcitationSetup, .highExcitationAssessment]
          premises .highExcitationSetup .highExcitationSetup
            (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremise context
          [.highExcitationSetup, .highExcitationAssessment]
          premises .highExcitationAssessment .highExcitationAssessment
            (by simp) (by rfl)
      exact
        atomClaim context .highExcitationResult .highExcitationResult
          (by rfl)
          (context.framework
            |>.nonharmonic_spectrum_and_packet_spreading_block_direct_classical_limit
              selectedSetup selectedAssessment)
  exact
    certifyRoute context .highExcitationClassicalLimit highExcitationRoute
      (by rfl)
      (by
        change routedArgument.RoutesSemanticallyCertified
          context.interpretAtom []
        intro routeId routeMem
        simp at routeMem)
      stepsSound
        (by rfl) (by rfl) (by rfl)

theorem repeated_observation_trajectory_route_is_semantically_realized
    (context : SemanticContext T)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (highExcitationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highExcitationClassicalLimit)
    (setup : context.framework.RepeatedObservationSetup)
    (calculation : context.framework.RepeatedObservationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .repeatedObservationTrajectory := by
  have setupClaim :=
    atomClaim context .observationSetup .repeatedObservationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .observationCalculation
      .repeatedObservationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom trajectoryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRepeatedObservationSetup,
        .supplyRepeatedObservationCalculation, .deriveTrajectoryLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateRepeatedObservationSetup
          .observationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyRepeatedObservationCalculation
          .observationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTrajectoryLimit
        [.operationalResult, .highExcitationResult,
          .observationSetup, .observationCalculation]
        .trajectoryResult (by decide)
      intro premises
      have selectedOperational :=
        atomOfPremise context
          [.operationalResult, .highExcitationResult,
            .observationSetup, .observationCalculation]
          premises .operationalResult .operationalUncertainty
            (by simp) (by rfl)
      have selectedHighExcitation :=
        atomOfPremise context
          [.operationalResult, .highExcitationResult,
            .observationSetup, .observationCalculation]
          premises .highExcitationResult .highExcitationResult
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.operationalResult, .highExcitationResult,
            .observationSetup, .observationCalculation]
          premises .observationSetup .repeatedObservationSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.operationalResult, .highExcitationResult,
            .observationSetup, .observationCalculation]
          premises .observationCalculation .repeatedObservationCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .trajectoryResult .trajectoryLimit
          (by rfl)
          (context.framework
            |>.repeated_observation_establishes_trajectory_limit
              selectedOperational selectedHighExcitation selectedSetup
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds trajectoryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.operationalMicroscope, .highExcitationClassicalLimit]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact operationalCertificate
    · exact highExcitationCertificate
  exact
    certifyRoute context .repeatedObservationTrajectory
      trajectoryRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem free_packet_spreading_route_is_semantically_realized
    (context : SemanticContext T)
    (gaussianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selectedGaussian)
    (trajectoryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedObservationTrajectory)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (highExcitationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highExcitationClassicalLimit)
    (setup : context.framework.FreePacketSpreadingSetup)
    (calculation : context.framework.FreePacketSpreadingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freePacketSpreading := by
  have setupClaim :=
    atomClaim context .freePacketSetup .freePacketSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .freePacketCalculation .freePacketCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom freePacketRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFreePacketSetup, .calculateFreePacket, .deriveFreePacketResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFreePacketSetup
        .freePacketSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateFreePacket
        .freePacketCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFreePacketResult
        [.gaussianResult, .trajectoryResult, .freePacketSetup,
          .freePacketCalculation]
        .freePacketResult (by decide)
      intro premises
      have selectedGaussian :=
        atomOfPremise context
          [.gaussianResult, .trajectoryResult, .freePacketSetup,
            .freePacketCalculation]
          premises .gaussianResult .selectedGaussianRelation
            (by simp) (by rfl)
      have selectedTrajectory :=
        atomOfPremise context
          [.gaussianResult, .trajectoryResult, .freePacketSetup,
            .freePacketCalculation]
          premises .trajectoryResult .trajectoryLimit
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.gaussianResult, .trajectoryResult, .freePacketSetup,
            .freePacketCalculation]
          premises .freePacketSetup .freePacketSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.gaussianResult, .trajectoryResult, .freePacketSetup,
            .freePacketCalculation]
          premises .freePacketCalculation .freePacketCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .freePacketResult .freePacketResult
          (by rfl)
          (context.framework
            |>.finite_free_packet_retains_classical_centre_and_quantum_broadening
              selectedGaussian selectedTrajectory selectedSetup
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds freePacketRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.selectedGaussian, .repeatedObservationTrajectory,
        .operationalMicroscope, .highExcitationClassicalLimit]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact gaussianCertificate
    · exact trajectoryCertificate
    · exact operationalCertificate
    · exact highExcitationCertificate
  exact
    certifyRoute context .freePacketSpreading freePacketRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem grating_classicality_route_is_semantically_realized
    (context : SemanticContext T)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (trajectoryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedObservationTrajectory)
    (highExcitationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highExcitationClassicalLimit)
    (setup : context.framework.GratingClassicalitySetup)
    (calculation : context.framework.GratingClassicalityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gratingClassicality := by
  have setupClaim :=
    atomClaim context .gratingSetup .gratingSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .gratingCalculation .gratingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom gratingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGratingSetup, .calculateGratingClassicality,
        .deriveGratingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGratingSetup
        .gratingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateGratingClassicality
        .gratingCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGratingResult
        [.operationalResult, .trajectoryResult, .gratingSetup,
          .gratingCalculation]
        .gratingResult (by decide)
      intro premises
      have selectedOperational :=
        atomOfPremise context
          [.operationalResult, .trajectoryResult, .gratingSetup,
            .gratingCalculation]
          premises .operationalResult .operationalUncertainty
            (by simp) (by rfl)
      have selectedTrajectory :=
        atomOfPremise context
          [.operationalResult, .trajectoryResult, .gratingSetup,
            .gratingCalculation]
          premises .trajectoryResult .trajectoryLimit
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.operationalResult, .trajectoryResult, .gratingSetup,
            .gratingCalculation]
          premises .gratingSetup .gratingSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.operationalResult, .trajectoryResult, .gratingSetup,
            .gratingCalculation]
          premises .gratingCalculation .gratingCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .gratingResult .gratingResult
          (by rfl)
          (context.framework
            |>.grating_localization_changes_the_regime_before_classical_comparison
              selectedOperational selectedTrajectory selectedSetup
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gratingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.operationalMicroscope, .repeatedObservationTrajectory,
        .highExcitationClassicalLimit]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact operationalCertificate
    · exact trajectoryCertificate
    · exact highExcitationCertificate
  exact
    certifyRoute context .gratingClassicality gratingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem jump_time_resolution_route_is_semantically_realized
    (context : SemanticContext T)
    (energyTimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .energyTimeMeasurement)
    (setup : context.framework.JumpTimeResolutionSetup)
    (calculation : context.framework.JumpTimeResolutionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .jumpTimeResolution := by
  have setupClaim :=
    atomClaim context .jumpTimeSetup .jumpTimeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .jumpTimeCalculation .jumpTimeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom jumpTimeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateJumpTimeSetup, .calculateJumpTimeResolution,
        .deriveJumpTimeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateJumpTimeSetup
        .jumpTimeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateJumpTimeResolution
        .jumpTimeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveJumpTimeResult
        [.energyTimeResult, .jumpTimeSetup, .jumpTimeCalculation]
        .jumpTimeResult (by decide)
      intro premises
      have selectedEnergyTime :=
        atomOfPremise context
          [.energyTimeResult, .jumpTimeSetup, .jumpTimeCalculation]
          premises .energyTimeResult .energyTimeResult
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.energyTimeResult, .jumpTimeSetup, .jumpTimeCalculation]
          premises .jumpTimeSetup .jumpTimeSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.energyTimeResult, .jumpTimeSetup, .jumpTimeCalculation]
          premises .jumpTimeCalculation .jumpTimeCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .jumpTimeResult .jumpTimeResult
          (by rfl)
          (context.framework
            |>.repeated_energy_determinations_localize_jump_only_within_resolution
              selectedEnergyTime selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds jumpTimeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.energyTimeMeasurement]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact energyTimeCertificate
  exact
    certifyRoute context .jumpTimeResolution jumpTimeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem causality_and_description_route_is_semantically_realized
    (context : SemanticContext T)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sequentialTransition)
    (trajectoryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedObservationTrajectory)
    (valueContextCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalValueContext)
    (highExcitationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highExcitationClassicalLimit)
    (setup : context.framework.CausalInterpretationSetup)
    (assessment : context.framework.CausalInterpretationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalityAndDescription := by
  have setupClaim :=
    atomClaim context .causalSetup .causalInterpretationSetup
      (by rfl) setup
  have assessmentClaim :=
    atomClaim context .causalAssessment .causalInterpretationAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom causalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCausalSetup, .supplyCausalAssessment,
        .deriveCausalInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCausalSetup
        .causalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCausalAssessment
        .causalAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveCausalInterpretation
        [.operationalResult, .sequentialTransitionResult,
          .trajectoryResult, .causalSetup, .causalAssessment]
        .causalResult (by decide)
      intro premises
      have selectedOperational :=
        atomOfPremise context
          [.operationalResult, .sequentialTransitionResult,
            .trajectoryResult, .causalSetup, .causalAssessment]
          premises .operationalResult .operationalUncertainty
            (by simp) (by rfl)
      have selectedTransition :=
        atomOfPremise context
          [.operationalResult, .sequentialTransitionResult,
            .trajectoryResult, .causalSetup, .causalAssessment]
          premises .sequentialTransitionResult .sequentialTransitionResult
            (by simp) (by rfl)
      have selectedTrajectory :=
        atomOfPremise context
          [.operationalResult, .sequentialTransitionResult,
            .trajectoryResult, .causalSetup, .causalAssessment]
          premises .trajectoryResult .trajectoryLimit
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.operationalResult, .sequentialTransitionResult,
            .trajectoryResult, .causalSetup, .causalAssessment]
          premises .causalSetup .causalInterpretationSetup
            (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremise context
          [.operationalResult, .sequentialTransitionResult,
            .trajectoryResult, .causalSetup, .causalAssessment]
          premises .causalAssessment .causalInterpretationAssessment
            (by simp) (by rfl)
      exact
        atomClaim context .causalResult .causalObservationInterpretation
          (by rfl)
          (context.framework
            |>.incomplete_present_knowledge_blocks_classical_causal_premise
              selectedOperational selectedTransition selectedTrajectory
                selectedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds causalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.operationalMicroscope, .sequentialTransition,
          .repeatedObservationTrajectory, .experimentalValueContext,
          .highExcitationClassicalLimit]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact operationalCertificate
    · exact transitionCertificate
    · exact trajectoryCertificate
    · exact valueContextCertificate
    · exact highExcitationCertificate
  exact
    certifyRoute context .causalityAndDescription causalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem addendum_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (setup : context.framework.ScopeAndAddendumSetup)
    (assessment : context.framework.ScopeAndAddendumAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .addendumAndScope := by
  have setupClaim :=
    atomClaim context .scopeSetup .scopeAndAddendumSetup
      (by rfl) setup
  have assessmentClaim :=
    atomClaim context .scopeAssessment .scopeAndAddendumAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .supplyScopeAssessment, .deriveQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup
        .scopeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedScope
        [.operationalResult, .scopeSetup, .scopeAssessment]
        .scopeResult (by decide)
      intro premises
      have selectedOperational :=
        atomOfPremise context
          [.operationalResult, .scopeSetup, .scopeAssessment]
          premises .operationalResult .operationalUncertainty
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.operationalResult, .scopeSetup, .scopeAssessment]
          premises .scopeSetup .scopeAndAddendumSetup
            (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremise context
          [.operationalResult, .scopeSetup, .scopeAssessment]
          premises .scopeAssessment .scopeAndAddendumAssessment
            (by simp) (by rfl)
      exact
        atomClaim context .scopeResult .qualifiedScopeAndAddendum
          (by rfl)
          (context.framework
            |>.addendum_corrects_mechanism_and_limits_scope
              selectedOperational selectedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.operationalMicroscope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact operationalCertificate
  exact
    certifyRoute context .addendumAndScope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_resonance_fluorescence_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .addendumAndScope)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (setup : context.framework.ResonanceFluorescenceSetup)
    (calculation : context.framework.ResonanceFluorescenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedResonanceFluorescence := by
  have setupClaim :=
    atomClaim context .resonanceSetup .resonanceSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .resonanceCalculation .resonanceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom resonanceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateResonanceSetup, .calculateResonanceFluorescence,
        .deriveQualifiedResonance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateResonanceSetup
        .resonanceSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculateResonanceFluorescence
          .resonanceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedResonance
        [.scopeResult, .resonanceSetup, .resonanceCalculation]
        .qualifiedResonanceResult (by decide)
      intro premises
      have selectedScope :=
        atomOfPremise context
          [.scopeResult, .resonanceSetup, .resonanceCalculation]
          premises .scopeResult .qualifiedScopeAndAddendum
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.scopeResult, .resonanceSetup, .resonanceCalculation]
          premises .resonanceSetup .resonanceSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.scopeResult, .resonanceSetup, .resonanceCalculation]
          premises .resonanceCalculation .resonanceCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .qualifiedResonanceResult
          .qualifiedResonanceResult (by rfl)
          (context.framework
            |>.magnetic_energy_determination_removes_phase_coherence_with_qualification
              selectedScope selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds resonanceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.addendumAndScope, .operationalMicroscope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact scopeCertificate
    · exact operationalCertificate
  exact
    certifyRoute context .qualifiedResonanceFluorescence
      resonanceRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem weak_quantization_route_is_semantically_realized
    (context : SemanticContext T)
    (energyTimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .energyTimeMeasurement)
    (setup : context.framework.WeakQuantizationSetup)
    (calculation : context.framework.WeakQuantizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakQuantization := by
  have setupClaim :=
    atomClaim context .weakQuantizationSetup .weakQuantizationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .weakQuantizationCalculation .weakQuantizationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        weakQuantizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWeakQuantizationSetup, .calculateWeakQuantization,
        .deriveWeakQuantizationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWeakQuantizationSetup
        .weakQuantizationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateWeakQuantization
        .weakQuantizationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveWeakQuantizationResult
        [.energyTimeResult, .weakQuantizationSetup,
          .weakQuantizationCalculation]
        .weakQuantizationResult (by decide)
      intro premises
      have selectedEnergyTime :=
        atomOfPremise context
          [.energyTimeResult, .weakQuantizationSetup,
            .weakQuantizationCalculation]
          premises .energyTimeResult .energyTimeResult
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.energyTimeResult, .weakQuantizationSetup,
            .weakQuantizationCalculation]
          premises .weakQuantizationSetup .weakQuantizationSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.energyTimeResult, .weakQuantizationSetup,
            .weakQuantizationCalculation]
          premises .weakQuantizationCalculation .weakQuantizationCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .weakQuantizationResult .weakQuantizationResult
          (by rfl)
          (context.framework
            |>.finite_measurement_interval_establishes_weak_quantization_scope
              selectedEnergyTime selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds weakQuantizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.energyTimeMeasurement]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact energyTimeCertificate
  exact
    certifyRoute context .weakQuantization weakQuantizationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem coupled_rotor_distinction_route_is_semantically_realized
    (context : SemanticContext T)
    (weakCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .weakQuantization)
    (energyTimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .energyTimeMeasurement)
    (setup : context.framework.CoupledRotorSetup)
    (calculation : context.framework.CoupledRotorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coupledRotorDistinction := by
  have setupClaim :=
    atomClaim context .coupledRotorSetup .coupledRotorSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .coupledRotorCalculation .coupledRotorCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom coupledRotorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCoupledRotorSetup, .calculateCoupledRotor,
        .deriveCoupledRotorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCoupledRotorSetup
        .coupledRotorSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateCoupledRotor
        .coupledRotorCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCoupledRotorResult
        [.weakQuantizationResult, .coupledRotorSetup,
          .coupledRotorCalculation]
        .coupledRotorResult (by decide)
      intro premises
      have selectedWeak :=
        atomOfPremise context
          [.weakQuantizationResult, .coupledRotorSetup,
            .coupledRotorCalculation]
          premises .weakQuantizationResult .weakQuantizationResult
            (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.weakQuantizationResult, .coupledRotorSetup,
            .coupledRotorCalculation]
          premises .coupledRotorSetup .coupledRotorSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.weakQuantizationResult, .coupledRotorSetup,
            .coupledRotorCalculation]
          premises .coupledRotorCalculation .coupledRotorCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .coupledRotorResult .coupledRotorResult
          (by rfl)
          (context.framework
            |>.coupled_system_and_decoupled_rotor_retain_distinct_energy_problems
              selectedWeak selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coupledRotorRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.weakQuantization, .energyTimeMeasurement]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact weakCertificate
    · exact energyTimeCertificate
  exact
    certifyRoute context .coupledRotorDistinction coupledRotorRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (operationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalMicroscope)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalKinematics)
    (energyTimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .energyTimeMeasurement)
    (gaussianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .selectedGaussian)
    (valueContextCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalValueContext)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sequentialTransition)
    (roleDistinctionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalGaussianDistinction)
    (highExcitationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highExcitationClassicalLimit)
    (trajectoryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .repeatedObservationTrajectory)
    (freePacketCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .freePacketSpreading)
    (gratingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gratingClassicality)
    (jumpTimeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .jumpTimeResolution)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalityAndDescription)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .addendumAndScope)
    (resonanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedResonanceFluorescence)
    (weakCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .weakQuantization)
    (rotorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coupledRotorDistinction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompletePaper
      [.operationalResult, .operationalKinematicsResult,
        .energyTimeResult, .gaussianResult,
        .experimentalValueContextResult, .sequentialTransitionResult,
        .roleDistinction, .highExcitationResult, .trajectoryResult,
        .freePacketResult, .gratingResult, .jumpTimeResult,
        .causalResult, .scopeResult, .qualifiedResonanceResult,
        .weakQuantizationResult, .coupledRotorResult]
      .completePaperResult (by decide)
    intro premises
    have selectedOperational :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .operationalResult
        .operationalUncertainty (by simp) (by rfl)
    have selectedKinematics :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .operationalKinematicsResult
        .operationalKinematicsResult (by simp) (by rfl)
    have selectedEnergyTime :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .energyTimeResult
        .energyTimeResult (by simp) (by rfl)
    have selectedGaussian :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .gaussianResult
        .selectedGaussianRelation (by simp) (by rfl)
    have selectedValueContext :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .experimentalValueContextResult
        .experimentalValueContextResult (by simp) (by rfl)
    have selectedTransition :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .sequentialTransitionResult
        .sequentialTransitionResult (by simp) (by rfl)
    have selectedRoleDistinction :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .roleDistinction
        .operationalGaussianRoleDistinction (by simp) (by rfl)
    have selectedHighExcitation :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .highExcitationResult
        .highExcitationResult (by simp) (by rfl)
    have selectedTrajectory :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .trajectoryResult
        .trajectoryLimit (by simp) (by rfl)
    have selectedFreePacket :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .freePacketResult
        .freePacketResult (by simp) (by rfl)
    have selectedGrating :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .gratingResult
        .gratingResult (by simp) (by rfl)
    have selectedJumpTime :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .jumpTimeResult
        .jumpTimeResult (by simp) (by rfl)
    have selectedCausal :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .causalResult
        .causalObservationInterpretation (by simp) (by rfl)
    have selectedScope :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .scopeResult
        .qualifiedScopeAndAddendum (by simp) (by rfl)
    have selectedResonance :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .qualifiedResonanceResult
        .qualifiedResonanceResult (by simp) (by rfl)
    have selectedWeak :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .weakQuantizationResult
        .weakQuantizationResult (by simp) (by rfl)
    have selectedRotor :=
      atomOfPremise context
        [.operationalResult, .operationalKinematicsResult,
          .energyTimeResult, .gaussianResult,
          .experimentalValueContextResult, .sequentialTransitionResult,
          .roleDistinction, .highExcitationResult, .trajectoryResult,
          .freePacketResult, .gratingResult, .jumpTimeResult,
          .causalResult, .scopeResult, .qualifiedResonanceResult,
          .weakQuantizationResult, .coupledRotorResult]
        premises .coupledRotorResult
        .coupledRotorResult (by simp) (by rfl)
    exact
      atomClaim context .completePaperResult .completePaperResult
        (by rfl)
        (context.framework.paper_conclusions_from_distinct_routes
          selectedOperational selectedKinematics selectedEnergyTime
            selectedGaussian selectedValueContext selectedTransition
            selectedRoleDistinction selectedHighExcitation
            selectedTrajectory selectedFreePacket selectedGrating
            selectedJumpTime selectedCausal selectedScope selectedResonance
            selectedWeak selectedRotor)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.operationalMicroscope, .operationalKinematics,
        .energyTimeMeasurement, .selectedGaussian, .experimentalValueContext,
        .sequentialTransition, .operationalGaussianDistinction,
        .highExcitationClassicalLimit, .repeatedObservationTrajectory,
        .freePacketSpreading, .gratingClassicality, .jumpTimeResolution,
        .causalityAndDescription, .addendumAndScope,
        .qualifiedResonanceFluorescence, .weakQuantization,
        .coupledRotorDistinction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact operationalCertificate
    · exact kinematicsCertificate
    · exact energyTimeCertificate
    · exact gaussianCertificate
    · exact valueContextCertificate
    · exact transitionCertificate
    · exact roleDistinctionCertificate
    · exact highExcitationCertificate
    · exact trajectoryCertificate
    · exact freePacketCertificate
    · exact gratingCertificate
    · exact jumpTimeCertificate
    · exact causalCertificate
    · exact scopeCertificate
    · exact resonanceCertificate
    · exact weakCertificate
    · exact rotorCertificate
  exact
    certifyRoute context .completePaper completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Heisenberg route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (microscopeSetup : context.framework.GammaMicroscopeSetup)
    (microscopeCorrection :
      context.framework.CorrectedGammaMicroscopeMechanism)
    (microscopeCalculation : context.framework.GammaMicroscopeCalculation)
    (kinematicsSetup : context.framework.OperationalKinematicsSetup)
    (kinematicsCalculation :
      context.framework.OperationalKinematicsCalculation)
    (energyTimeSetup : context.framework.EnergyTimeMeasurementSetup)
    (energyTimeCalculation :
      context.framework.EnergyTimeMeasurementCalculation)
    (gaussianSetup : context.framework.SelectedGaussianSetup)
    (gaussianCalculation :
      context.framework.SelectedGaussianTransformCalculation)
    (valueContextSetup : context.framework.ExperimentalValueContextSetup)
    (valueContextCalculation :
      context.framework.ExperimentalValueContextCalculation)
    (transitionSetup : context.framework.SequentialTransitionSetup)
    (transitionCalculation :
      context.framework.SequentialTransitionCalculation)
    (roleAssessment : context.framework.OperationalGaussianRoleAssessment)
    (highExcitationSetup :
      context.framework.HighExcitationClassicalLimitSetup)
    (highExcitationAssessment :
      context.framework.HighExcitationClassicalLimitAssessment)
    (trajectorySetup : context.framework.RepeatedObservationSetup)
    (trajectoryCalculation :
      context.framework.RepeatedObservationCalculation)
    (freePacketSetup : context.framework.FreePacketSpreadingSetup)
    (freePacketCalculation :
      context.framework.FreePacketSpreadingCalculation)
    (gratingSetup : context.framework.GratingClassicalitySetup)
    (gratingCalculation : context.framework.GratingClassicalityCalculation)
    (jumpTimeSetup : context.framework.JumpTimeResolutionSetup)
    (jumpTimeCalculation : context.framework.JumpTimeResolutionCalculation)
    (causalSetup : context.framework.CausalInterpretationSetup)
    (causalAssessment : context.framework.CausalInterpretationAssessment)
    (scopeSetup : context.framework.ScopeAndAddendumSetup)
    (scopeAssessment : context.framework.ScopeAndAddendumAssessment)
    (resonanceSetup : context.framework.ResonanceFluorescenceSetup)
    (resonanceCalculation :
      context.framework.ResonanceFluorescenceCalculation)
    (weakSetup : context.framework.WeakQuantizationSetup)
    (weakCalculation : context.framework.WeakQuantizationCalculation)
    (rotorSetup : context.framework.CoupledRotorSetup)
    (rotorCalculation : context.framework.CoupledRotorCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have operationalCertificate :=
    operational_microscope_route_is_semantically_realized context
      microscopeSetup microscopeCorrection microscopeCalculation
  have kinematicsCertificate :=
    operational_kinematics_route_is_semantically_realized context
      kinematicsSetup kinematicsCalculation
  have energyTimeCertificate :=
    energy_time_measurement_route_is_semantically_realized context
      energyTimeSetup energyTimeCalculation
  have gaussianCertificate :=
    selected_gaussian_route_is_semantically_realized context gaussianSetup
      gaussianCalculation
  have valueContextCertificate :=
    experimental_value_context_route_is_semantically_realized context
      valueContextSetup valueContextCalculation
  have transitionCertificate :=
    sequential_transition_route_is_semantically_realized context
      valueContextCertificate transitionSetup transitionCalculation
  have roleDistinctionCertificate :=
    operational_gaussian_distinction_route_is_semantically_realized context
      operationalCertificate gaussianCertificate roleAssessment
  have highExcitationCertificate :=
    high_excitation_classical_limit_route_is_semantically_realized context
      highExcitationSetup highExcitationAssessment
  have trajectoryCertificate :=
    repeated_observation_trajectory_route_is_semantically_realized context
      operationalCertificate highExcitationCertificate trajectorySetup
        trajectoryCalculation
  have freePacketCertificate :=
    free_packet_spreading_route_is_semantically_realized context
      gaussianCertificate trajectoryCertificate operationalCertificate
        highExcitationCertificate freePacketSetup freePacketCalculation
  have gratingCertificate :=
    grating_classicality_route_is_semantically_realized context
      operationalCertificate trajectoryCertificate highExcitationCertificate
        gratingSetup gratingCalculation
  have jumpTimeCertificate :=
    jump_time_resolution_route_is_semantically_realized context
      energyTimeCertificate jumpTimeSetup jumpTimeCalculation
  have causalCertificate :=
    causality_and_description_route_is_semantically_realized context
      operationalCertificate transitionCertificate trajectoryCertificate
        valueContextCertificate highExcitationCertificate causalSetup
          causalAssessment
  have scopeCertificate :=
    addendum_and_scope_route_is_semantically_realized context
      operationalCertificate scopeSetup scopeAssessment
  have resonanceCertificate :=
    qualified_resonance_fluorescence_route_is_semantically_realized context
      scopeCertificate operationalCertificate resonanceSetup
        resonanceCalculation
  have weakCertificate :=
    weak_quantization_route_is_semantically_realized context
      energyTimeCertificate weakSetup weakCalculation
  have rotorCertificate :=
    coupled_rotor_distinction_route_is_semantically_realized context
      weakCertificate energyTimeCertificate rotorSetup rotorCalculation
  have completeCertificate :=
    complete_paper_route_is_semantically_realized context
      operationalCertificate kinematicsCertificate energyTimeCertificate
        gaussianCertificate valueContextCertificate transitionCertificate
          roleDistinctionCertificate highExcitationCertificate
            trajectoryCertificate freePacketCertificate gratingCertificate
              jumpTimeCertificate causalCertificate scopeCertificate
                resonanceCertificate weakCertificate rotorCertificate
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (microscopeSetup : context.framework.GammaMicroscopeSetup)
    (microscopeCorrection :
      context.framework.CorrectedGammaMicroscopeMechanism)
    (microscopeCalculation : context.framework.GammaMicroscopeCalculation)
    (kinematicsSetup : context.framework.OperationalKinematicsSetup)
    (kinematicsCalculation :
      context.framework.OperationalKinematicsCalculation)
    (energyTimeSetup : context.framework.EnergyTimeMeasurementSetup)
    (energyTimeCalculation :
      context.framework.EnergyTimeMeasurementCalculation)
    (gaussianSetup : context.framework.SelectedGaussianSetup)
    (gaussianCalculation :
      context.framework.SelectedGaussianTransformCalculation)
    (valueContextSetup : context.framework.ExperimentalValueContextSetup)
    (valueContextCalculation :
      context.framework.ExperimentalValueContextCalculation)
    (transitionSetup : context.framework.SequentialTransitionSetup)
    (transitionCalculation :
      context.framework.SequentialTransitionCalculation)
    (roleAssessment : context.framework.OperationalGaussianRoleAssessment)
    (highExcitationSetup :
      context.framework.HighExcitationClassicalLimitSetup)
    (highExcitationAssessment :
      context.framework.HighExcitationClassicalLimitAssessment)
    (trajectorySetup : context.framework.RepeatedObservationSetup)
    (trajectoryCalculation :
      context.framework.RepeatedObservationCalculation)
    (freePacketSetup : context.framework.FreePacketSpreadingSetup)
    (freePacketCalculation :
      context.framework.FreePacketSpreadingCalculation)
    (gratingSetup : context.framework.GratingClassicalitySetup)
    (gratingCalculation : context.framework.GratingClassicalityCalculation)
    (jumpTimeSetup : context.framework.JumpTimeResolutionSetup)
    (jumpTimeCalculation : context.framework.JumpTimeResolutionCalculation)
    (causalSetup : context.framework.CausalInterpretationSetup)
    (causalAssessment : context.framework.CausalInterpretationAssessment)
    (scopeSetup : context.framework.ScopeAndAddendumSetup)
    (scopeAssessment : context.framework.ScopeAndAddendumAssessment)
    (resonanceSetup : context.framework.ResonanceFluorescenceSetup)
    (resonanceCalculation :
      context.framework.ResonanceFluorescenceCalculation)
    (weakSetup : context.framework.WeakQuantizationSetup)
    (weakCalculation : context.framework.WeakQuantizationCalculation)
    (rotorSetup : context.framework.CoupledRotorSetup)
    (rotorCalculation : context.framework.CoupledRotorCalculation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context microscopeSetup
      microscopeCorrection microscopeCalculation kinematicsSetup
        kinematicsCalculation energyTimeSetup energyTimeCalculation
          gaussianSetup gaussianCalculation valueContextSetup
            valueContextCalculation transitionSetup transitionCalculation
              roleAssessment highExcitationSetup highExcitationAssessment
                trajectorySetup trajectoryCalculation freePacketSetup
                  freePacketCalculation gratingSetup gratingCalculation
                    jumpTimeSetup jumpTimeCalculation causalSetup
                      causalAssessment scopeSetup scopeAssessment
                        resonanceSetup resonanceCalculation weakSetup
                          weakCalculation rotorSetup rotorCalculation
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.Heisenberg1927
