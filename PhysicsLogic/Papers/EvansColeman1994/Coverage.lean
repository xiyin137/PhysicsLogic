import PhysicsLogic.Papers.EvansColeman1994
import PhysicsLogic.Papers.EvansColeman1994.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Evans-Coleman 1994

Every source-map atom is interpreted by paper-local radiation-fluid
semantics. Implication-valued numerical and scope calculations remain
independent source contracts, while every nonempty result step reconstructs
its exact physical inputs from ClaimsHold.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994

open PhysicsLogic.Logic

structure SemanticContext (T : EvansColemanTypes) where
  framework : RadiationFluidCollapseContext T

namespace SemanticContext

variable {T : EvansColemanTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .thresholdSetup => context.framework.ThresholdSetup
  | .thresholdOutcomeCalculation =>
      context.framework.ThresholdOutcomeCalculation
  | .massScalingCalculation => context.framework.MassScalingCalculation
  | .vanishingMassBridge => context.framework.VanishingMassBridge
  | .establishedCriticalScaling =>
      context.framework.QualifiedCriticalScaling
  | .selfSimilarConstructionSetup =>
      context.framework.SelfSimilarConstructionSetup
  | .selfSimilarConstructionCalculation =>
      context.framework.SelfSimilarConstructionCalculation
  | .notAsymptoticallyFlat =>
      ¬context.framework.asymptoticallyFlatAt
        context.framework.selfSimilarSolution
        context.framework.asymptoticExteriorRegime
  | .localSimilarityScopeBridge => context.framework.LocalSimilarityScopeBridge
  | .sonicCharacteristic => context.framework.SelectedSonicCharacteristicAt
  | .localSelfSimilarResult =>
      context.framework.selfSimilarSolutionCalculatedAt
          context.framework.selfSimilarSolution
          context.framework.similarityIndex /\
        ¬context.framework.asymptoticallyFlatAt
            context.framework.selfSimilarSolution
            context.framework.asymptoticExteriorRegime /\
          context.framework.SelectedLocalCriticalAsymptoticsAt /\
            context.framework.SelectedRegularityAt /\
            context.framework.SelectedCalibratedSimilarityGeometryAt
  | .intermediateAsymptoticCalculation =>
      context.framework.IntermediateAsymptoticCalculation
  | .intermediateAsymptoticResult =>
      context.framework.SelectedTransientSimilarityAt
  | .criticalContinuationExpectation => context.framework.PreciselyCriticalContinuationExpectation
  | .noncriticalNonpersistence => context.framework.SelectedNoncriticalNonpersistenceAt
  | .qualifiedSingularityInterpretation =>
      context.framework.QualifiedSingularityInterpretation
  | .criticalSetMeasureZeroExpectation => context.framework.CriticalSetZeroMeasureExpectation
  | .curvatureCalculation => context.framework.SelectedCurvatureCalculationAt
  | .indexCalibration => context.framework.SelectedIndexCalibrationAt
  | .lapseCalculation => context.framework.SelectedLapseCalculationAt
  | .singularityLimits => context.framework.SelectedSingularityLimitsAt
  | .observerTransport => context.framework.SelectedObserverTransportAt
  | .observedRedshift => context.framework.SelectedObservedRedshiftAt
  | .crossModelExponentInterpretation =>
      context.framework.CrossModelExponentInterpretation
  | .completePaperConclusions =>
      RadiationFluidCollapseContext.PaperConclusions context.framework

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
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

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

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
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
  · exact outputs

private theorem certifyDependentRoute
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

theorem threshold_scaling_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ThresholdSetup)
    (outcomeCalculation : context.framework.ThresholdOutcomeCalculation)
    (massCalculation : context.framework.MassScalingCalculation)
    (limitBridge : context.framework.VanishingMassBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thresholdScaling := by
  apply certifyIndependentRoute context .thresholdScaling thresholdRoute
    (by rfl) (by rfl)
  · intro stepId stepMem
    simp [thresholdRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateThresholdSetup
        .thresholdSetup .thresholdSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .calculateThresholdOutcomes .outcomeCalculation
        .thresholdOutcomeCalculation (by decide) (by rfl)
        outcomeCalculation
    · exact certifyPremiseFreeAtomStep context
        .fitBlackHoleMassScaling .massCalculation
        .massScalingCalculation (by decide) (by rfl) massCalculation
    · exact certifyPremiseFreeAtomStep context .stateVanishingMassBridge
        .limitBridge .vanishingMassBridge (by decide) (by rfl)
        limitBridge
    · apply certifyPremiseAwareStep context .inferCriticalScaling
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .limitBridge]
        .criticalScaling (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.thresholdSetup, .outcomeCalculation, .massCalculation,
            .limitBridge]
          premises .thresholdSetup .thresholdSetup (by simp) (by rfl)
      have selectedOutcome :=
        atomOfPremise context
          [.thresholdSetup, .outcomeCalculation, .massCalculation,
            .limitBridge]
          premises .outcomeCalculation .thresholdOutcomeCalculation
          (by simp) (by rfl)
      have selectedMass :=
        atomOfPremise context
          [.thresholdSetup, .outcomeCalculation, .massCalculation,
            .limitBridge]
          premises .massCalculation .massScalingCalculation
          (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context
          [.thresholdSetup, .outcomeCalculation, .massCalculation,
            .limitBridge]
          premises .limitBridge .vanishingMassBridge (by simp) (by rfl)
      have result :=
        context.framework.radiation_fluid_inputs_establish_qualified_critical_scaling
          selectedSetup selectedOutcome selectedMass selectedBridge
      exact atomClaim context .criticalScaling
        .establishedCriticalScaling (by rfl) result
  · rfl
  · rfl
  · rfl

theorem local_self_similar_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SelfSimilarConstructionSetup)
    (calculation : context.framework.SelfSimilarConstructionCalculation)
    (scopeBridge : context.framework.LocalSimilarityScopeBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localSelfSimilarConstruction := by
  apply certifyIndependentRoute context .localSelfSimilarConstruction
    similarityRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [similarityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSimilaritySetup
        .similaritySetup .selfSimilarConstructionSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .calculateSelfSimilarSolution .similarityCalculation
        .selfSimilarConstructionCalculation (by decide) (by rfl)
        calculation
    · apply certifyPremiseAwareStep context .retainNonAsymptoticFlatness
        [.similaritySetup, .similarityCalculation] .notAsymptoticallyFlat (by decide)
      intro premises
      have selectedSetup := atomOfPremise context [.similaritySetup, .similarityCalculation]
        premises .similaritySetup .selfSimilarConstructionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context [.similaritySetup, .similarityCalculation]
        premises .similarityCalculation .selfSimilarConstructionCalculation (by simp) (by rfl)
      exact atomClaim context .notAsymptoticallyFlat .notAsymptoticallyFlat (by rfl)
        (context.framework.calibrated_similarity_construction_excludes_asymptotic_flatness
          selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveSonicCharacteristic
        [.similaritySetup, .similarityCalculation] .sonicCharacteristic (by decide)
      intro premises
      have selectedSetup := atomOfPremise context [.similaritySetup, .similarityCalculation]
        premises .similaritySetup .selfSimilarConstructionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context [.similaritySetup, .similarityCalculation]
        premises .similarityCalculation .selfSimilarConstructionCalculation (by simp) (by rfl)
      exact atomClaim context .sonicCharacteristic .sonicCharacteristic (by rfl)
        (context.framework.the_constructed_sonic_surface_is_a_fluid_characteristic
          selectedSetup selectedCalculation)
    · exact certifyPremiseFreeAtomStep context .stateLocalScopeBridge
        .localScopeBridge .localSimilarityScopeBridge
          (by decide) (by rfl) scopeBridge
    · apply certifyPremiseAwareStep context .inferLocalSimilarityResult
        [.similaritySetup, .similarityCalculation,
          .notAsymptoticallyFlat, .localScopeBridge]
        .localSimilarityResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.similaritySetup, .similarityCalculation,
            .notAsymptoticallyFlat, .localScopeBridge]
          premises .similaritySetup .selfSimilarConstructionSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.similaritySetup, .similarityCalculation,
            .notAsymptoticallyFlat, .localScopeBridge]
          premises .similarityCalculation
          .selfSimilarConstructionCalculation (by simp) (by rfl)
      have selectedNonflat :=
        atomOfPremise context
          [.similaritySetup, .similarityCalculation,
            .notAsymptoticallyFlat, .localScopeBridge]
          premises .notAsymptoticallyFlat .notAsymptoticallyFlat
          (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context
          [.similaritySetup, .similarityCalculation,
            .notAsymptoticallyFlat, .localScopeBridge]
          premises .localScopeBridge .localSimilarityScopeBridge
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.regularity_calculation_constructs_local_self_similar_solution
            selectedSetup selectedCalculation selectedNonflat
              selectedBridge
      exact atomClaim context .localSimilarityResult
        .localSelfSimilarResult (by rfl)
          ⟨result.1, result.2.1, result.2.2.1, result.2.2.2,
            context.framework
              |>.self_similar_route_retains_sonic_regular_eigenvalue_and_nonflat_asymptotics
                selectedSetup selectedCalculation⟩
  · rfl
  · rfl
  · rfl

theorem intermediate_asymptotic_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.IntermediateAsymptoticCalculation)
    (criticalContinuation : context.framework.PreciselyCriticalContinuationExpectation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .intermediateAsymptotics := by
  apply certifyIndependentRoute context .intermediateAsymptotics
    intermediateRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [intermediateRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .calculateIntermediateAsymptotic .intermediateCalculation
        .intermediateAsymptoticCalculation (by decide) (by rfl)
        calculation
    · apply certifyPremiseAwareStep context .inferIntermediateAsymptotic
        [.intermediateCalculation]
        .intermediateResult (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context
          [.intermediateCalculation]
          premises .intermediateCalculation
          .intermediateAsymptoticCalculation (by simp) (by rfl)
      have result :=
        context.framework
          |>.finite_numerical_comparison_establishes_transient_similarity
            selectedCalculation
      exact atomClaim context .intermediateResult
        .intermediateAsymptoticResult (by rfl) result
    · exact certifyPremiseFreeAtomStep context
        .retainCriticalContinuationExpectation .criticalContinuationExpectation
        .criticalContinuationExpectation (by decide) (by rfl) criticalContinuation
    · apply certifyPremiseAwareStep context .deriveNoncriticalNonpersistence
        [.intermediateCalculation, .criticalContinuationExpectation] .noncriticalNonpersistence (by decide)
      intro premises
      have selectedCalculation := atomOfPremise context
        [.intermediateCalculation, .criticalContinuationExpectation]
        premises .intermediateCalculation .intermediateAsymptoticCalculation (by simp) (by rfl)
      have selectedContinuation := atomOfPremise context
        [.intermediateCalculation, .criticalContinuationExpectation]
        premises .criticalContinuationExpectation .criticalContinuationExpectation (by simp) (by rfl)
      exact atomClaim context .noncriticalNonpersistence .noncriticalNonpersistence (by rfl)
        (context.framework.noncritical_nonpersistence_requires_the_separate_continuation_expectation
          selectedCalculation selectedContinuation)
  · rfl
  · rfl
  · rfl

theorem qualified_singularity_route_is_semantically_realized
    (context : SemanticContext T)
    (curvatureCalculation : context.framework.SelectedCurvatureCalculationAt)
    (indexCalibration : context.framework.SelectedIndexCalibrationAt)
    (lapseCalculation : context.framework.SelectedLapseCalculationAt)
    (observerTransport : context.framework.SelectedObserverTransportAt)
    (interpretation : context.framework.QualifiedSingularityInterpretation)
    (criticalSetExpectation : context.framework.CriticalSetZeroMeasureExpectation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedSingularity := by
  apply certifyIndependentRoute context .qualifiedSingularity
    singularityRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [singularityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .importCurvatureCalculation .curvatureCalculation .curvatureCalculation
        (by decide) (by rfl) curvatureCalculation
    · exact certifyPremiseFreeAtomStep context
        .stateIndexCalibration .indexCalibration .indexCalibration
        (by decide) (by rfl) indexCalibration
    · exact certifyPremiseFreeAtomStep context
        .importLapseCalculation .lapseCalculation .lapseCalculation
        (by decide) (by rfl) lapseCalculation
    · apply certifyPremiseAwareStep context .deriveSingularityLimits
        [.curvatureCalculation, .indexCalibration, .lapseCalculation]
        .singularityLimits (by decide)
      intro premises
      have selectedCurvature := atomOfPremise context
        [.curvatureCalculation, .indexCalibration, .lapseCalculation]
        premises .curvatureCalculation .curvatureCalculation (by simp) (by rfl)
      have selectedCalibration := atomOfPremise context
        [.curvatureCalculation, .indexCalibration, .lapseCalculation]
        premises .indexCalibration .indexCalibration (by simp) (by rfl)
      have selectedLapse := atomOfPremise context
        [.curvatureCalculation, .indexCalibration, .lapseCalculation]
        premises .lapseCalculation .lapseCalculation (by simp) (by rfl)
      exact atomClaim context .singularityLimits .singularityLimits (by rfl)
        (context.framework.calculated_curvature_and_lapse_asymptotics_establish_the_selected_limits
          selectedCurvature selectedCalibration selectedLapse)
    · exact certifyPremiseFreeAtomStep context
        .stateObserverTransport .observerTransport .observerTransport
        (by decide) (by rfl) observerTransport
    · apply certifyPremiseAwareStep context .deriveObservedRedshift
        [.indexCalibration, .lapseCalculation, .observerTransport]
        .observedRedshift (by decide)
      intro premises
      have selectedCalibration := atomOfPremise context
        [.indexCalibration, .lapseCalculation, .observerTransport]
        premises .indexCalibration .indexCalibration (by simp) (by rfl)
      have selectedLapse := atomOfPremise context
        [.indexCalibration, .lapseCalculation, .observerTransport]
        premises .lapseCalculation .lapseCalculation (by simp) (by rfl)
      have selectedTransport := atomOfPremise context
        [.indexCalibration, .lapseCalculation, .observerTransport]
        premises .observerTransport .observerTransport (by simp) (by rfl)
      exact atomClaim context .observedRedshift .observedRedshift (by rfl)
        (context.framework.lapse_and_observer_transport_establish_infinite_redshift
          selectedCalibration selectedLapse selectedTransport)
    · exact certifyPremiseFreeAtomStep context
        .retainQualifiedSingularityInterpretation .singularityInterpretation
        .qualifiedSingularityInterpretation (by decide) (by rfl) interpretation
    · exact certifyPremiseFreeAtomStep context
        .retainMeasureZeroExpectation .measureZeroExpectation
        .criticalSetMeasureZeroExpectation (by decide) (by rfl) criticalSetExpectation
  · rfl
  · rfl
  · rfl

theorem cross_model_exponent_route_is_semantically_realized
    (context : SemanticContext T)
    (interpretation : context.framework.CrossModelExponentInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .crossModelExponent := by
  apply certifyIndependentRoute context .crossModelExponent
    exponentRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [exponentRoute] at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context
      .retainCrossModelExponentInterpretation .exponentInterpretation
      .crossModelExponentInterpretation (by decide) (by rfl)
      interpretation
  · rfl
  · rfl
  · rfl

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (thresholdCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thresholdScaling)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localSelfSimilarConstruction)
    (intermediateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .intermediateAsymptotics)
    (singularityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedSingularity)
    (exponentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .crossModelExponent) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thresholdScaling, .localSelfSimilarConstruction,
        .intermediateAsymptotics, .qualifiedSingularity,
        .crossModelExponent]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact thresholdCertificate
    · exact similarityCertificate
    · exact intermediateCertificate
    · exact singularityCertificate
    · exact exponentCertificate
  apply certifyDependentRoute context .completeAssessment completeRoute
    (by rfl) dependencies
  · intro stepId stepMem
    simp [completeRoute] at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.thresholdSetup, .massCalculation, .criticalScaling,
        .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
        .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
        .exponentInterpretation]
      .completeResult (by decide)
    intro premises
    have selectedThresholdSetup :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .thresholdSetup .thresholdSetup (by simp) (by rfl)
    have selectedMassCalculation :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .massCalculation .massScalingCalculation
        (by simp) (by rfl)
    have scaling :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .criticalScaling .establishedCriticalScaling
        (by simp) (by rfl)
    have localResult :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .localSimilarityResult .localSelfSimilarResult
        (by simp) (by rfl)
    have intermediate :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .intermediateResult .intermediateAsymptoticResult
        (by simp) (by rfl)
    have sonicCharacteristic :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .sonicCharacteristic .sonicCharacteristic (by simp) (by rfl)
    have singularityLimits :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .singularityLimits .singularityLimits (by simp) (by rfl)
    have criticalContinuation :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .criticalContinuationExpectation .criticalContinuationExpectation
        (by simp) (by rfl)
    have singularity :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .singularityInterpretation
          .qualifiedSingularityInterpretation (by simp) (by rfl)
    have noncriticalNonpersistence := atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .noncriticalNonpersistence .noncriticalNonpersistence (by simp) (by rfl)
    have observedRedshift :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .observedRedshift .observedRedshift (by simp) (by rfl)
    have criticalSetExpectation :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .measureZeroExpectation .criticalSetMeasureZeroExpectation
        (by simp) (by rfl)
    have exponent :=
      atomOfPremise context
        [.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation]
        premises .exponentInterpretation
          .crossModelExponentInterpretation (by simp) (by rfl)
    have thresholdFormulaPackage :=
      context.framework
        |>.threshold_and_mass_scaling_retain_selected_formula_package
          selectedThresholdSetup selectedMassCalculation
    have result :
        RadiationFluidCollapseContext.PaperConclusions context.framework :=
      { sharedScaling := scaling.1
        nonvacuousThresholdMassScaling := scaling.2
        thresholdFormulaPackage := thresholdFormulaPackage
        thresholdFitSourceFormulas :=
          context.framework
            |>.threshold_fit_retains_original_critical_strength_coefficient_and_grids
              selectedThresholdSetup selectedMassCalculation
        selfSimilarGeometrySourceFormulas := localResult.2.2.2.2
        actualRegularity := localResult.2.2.2.1
        actualSonicCharacteristic := sonicCharacteristic
        transientSimilarity := intermediate
        criticalPersistenceUnderExpectation := criticalContinuation
        noncriticalNonpersistenceUnderExpectation := noncriticalNonpersistence
        singularityLimits := singularityLimits
        observedRedshiftUnderTransport := observedRedshift
        selfSimilarSolutionCalculated := localResult.1
        localSelfSimilarSolution := localResult.2.2.1
        notGlobalAsymptoticModel := localResult.2.1
        singularitySuggestedNotEstablished :=
          singularity
        criticalSetNullUnderExpectation := criticalSetExpectation
        crossModelExponentAgreement := exponent.1
        exponentAgreementInterpretedNotProved :=
          ⟨exponent.2.1, exponent.2.2⟩ }
    exact atomClaim context .completeResult .completePaperConclusions
      (by rfl) result
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (thresholdCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thresholdScaling)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localSelfSimilarConstruction)
    (intermediateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .intermediateAsymptotics)
    (singularityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedSingularity)
    (exponentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .crossModelExponent)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeAssessment) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | thresholdScaling => exact thresholdCertificate
  | localSelfSimilarConstruction => exact similarityCertificate
  | intermediateAsymptotics => exact intermediateCertificate
  | qualifiedSingularity => exact singularityCertificate
  | crossModelExponent => exact exponentCertificate
  | completeAssessment => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.EvansColeman1994
