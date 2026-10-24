import PhysicsLogic.Papers.Nordtvedt1968
import PhysicsLogic.Papers.Nordtvedt1968.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Nordtvedt 1968

Every source-map atom is interpreted by paper-local proposition-valued
semantics.  Dependent routes recover their physical inputs from certified
predecessor outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nordtvedt1968

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : MassiveBodyTypes) where
  framework : MassiveBodyFramework T

namespace SemanticContext

variable {T : MassiveBodyTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .paperScope =>
      context.framework.PaperScope
  | .testElementGeodesicPrinciple =>
      context.framework.TestElementGeodesicPrinciple
  | .massiveBodyQuestionAssessment =>
      context.framework.MassiveBodyQuestionAssessment
  | .massiveBodyQuestionOpen =>
      context.framework.MassiveBodyQuestionRemainsOpen
  | .operationalRatioSetup =>
      context.framework.OperationalRatioSetup
  | .generalMetricCalculation =>
      context.framework.GeneralMetricCalculation
  | .metricProbeResult =>
      context.framework.metricExpansionApplies
          context.framework.generalMetric context.framework.einsteinTheory
            context.framework.weakSlowRegime /\
        context.framework.metricExpansionApplies
          context.framework.generalMetric context.framework.bransDickeTheory
            context.framework.weakSlowRegime /\
        context.framework.coefficientsDescribeMetric
          context.framework.einsteinCoefficients context.framework.generalMetric
            context.framework.einsteinTheory context.framework.weakSlowRegime /\
        context.framework.previouslyConstrainedMetricData
          context.framework.einsteinCoefficients /\
        context.framework.newlyProbedMetricCombination
          context.framework.einsteinCoefficients
  | .bransDickeCoefficientCalculation =>
      context.framework.BransDickeCoefficientCalculation
  | .equationFortyCoefficientFormula =>
      context.framework.SelectedEquationFortyCoefficientFormulaAt
  | .equationFortyFailureBridge =>
      context.framework.EquationFortyFailureBridge
  | .bransDickeCoefficientFailure =>
      context.framework.coefficientsDescribeMetric
          context.framework.bransDickeCoefficients
            context.framework.generalMetric context.framework.bransDickeTheory
              context.framework.weakSlowRegime /\
        Not (context.framework.satisfiesStationaryCancellationA
          context.framework.bransDickeCoefficients)
  | .stationaryTwoBodySetup =>
      context.framework.StationaryTwoBodySetup
  | .stationaryTwoBodyCalculation =>
      context.framework.StationaryTwoBodyAccelerationCalculation
  | .stationaryTheoryComparison =>
      context.framework.gravitationalToInertialRatio
          context.framework.twoBodySystem context.framework.einsteinTheory
            context.framework.unitRatio context.framework.weakSlowRegime /\
        context.framework.anomalousInverseSquareAcceleration
          context.framework.twoBodySystem context.framework.bransDickeTheory
            context.framework.circularStationaryMotion
              context.framework.externalField context.framework.weakSlowRegime
  | .bransDickeResponseSetup =>
      context.framework.BransDickeSelfGravityResponseSetup
  | .bransDickeFreeFallScope =>
      context.framework.BransDickeExtendedFreeFallScope
  | .bransDickeBodyResponseCalculation =>
      context.framework.BransDickeBodyResponseCalculation
  | .equationThreeResponseFormula =>
      context.framework.SelectedEquationThreeResponseFormulaAt
  | .bransDickeResponseDifferenceBridge =>
      context.framework
        |>.BransDickeResponseDifferenceRealizesSelectedFreeFallDifference
  | .bransDickeExtendedFreeFallViolation =>
      context.framework.BransDickeMassiveBodyEquivalenceFailure
  | .gasSphereSetup =>
      context.framework.EquilibriumGasSphereSetup
  | .gasSphereCalculation =>
      context.framework.GasSphereVirialCalculation
  | .gasSphereTheoryComparison =>
      context.framework.massiveBodyRatioTested
          context.framework.massRatioObservable context.framework.gaseousSphere
            context.framework.einsteinTheory context.framework.weakSlowRegime /\
        context.framework.gravitationalToInertialRatio
          context.framework.gaseousSphere context.framework.einsteinTheory
            context.framework.unitRatio context.framework.weakSlowRegime /\
        context.framework.anomalousInverseSquareAcceleration
          context.framework.gaseousSphere context.framework.bransDickeTheory
            context.framework.equilibriumSphereMotion
              context.framework.externalField context.framework.weakSlowRegime
  | .testElementUnitRatioBridge =>
      context.framework.TestElementGeodesicRealizesUnitRatio
  | .testTwoBodyFreeFallBridge =>
      context.framework.TestTwoBodyFreeFallBridge
  | .testSphereFreeFallBridge =>
      context.framework.TestSphereFreeFallBridge
  | .selectedFreeFallBridge =>
      context.framework.SelectedTestAndMassiveFreeFallBridge
  | .selectedTestMassiveFreeFallAgreement =>
      context.framework.equivalence.freeFallResult
          context.framework.testBody context.framework.selectedTrial =
        context.framework.equivalence.freeFallResult
          context.framework.twoBodySystem context.framework.selectedTrial ∧
        context.framework.equivalence.freeFallResult
            context.framework.testBody context.framework.selectedTrial =
          context.framework.equivalence.freeFallResult
            context.framework.gaseousSphere context.framework.selectedTrial
  | .nonstationarySetup =>
      context.framework.NonstationarySetup
  | .nonstationaryCalculation =>
      context.framework.NonstationaryAccelerationCalculation
  | .oscillatoryZeroAverage =>
      context.framework.OscillatoryZeroAverageResult
  | .coordinateInterpretationAssessment =>
      context.framework.CoordinateInterpretationRemainsOpen
  | .coordinateInterpretationOpen =>
      context.framework.periodAverageOfObservable
          context.framework.oscillatoryAccelerationObservable
            context.framework.inclinedCircularMotion context.framework.zeroAverage
              context.framework.weakSlowRegime /\
        context.framework.periodAverageOfObservable
          context.framework.oscillatoryAccelerationObservable
            context.framework.ellipticalMotion context.framework.zeroAverage
              context.framework.weakSlowRegime /\
        context.framework.periodAverageOfObservable
          context.framework.oscillatoryAccelerationObservable
            context.framework.pulsatingSphereMotion context.framework.zeroAverage
              context.framework.weakSlowRegime /\
        context.framework.CoordinateInterpretationRemainsOpen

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

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.PaperScope)
    (geodesic : context.framework.TestElementGeodesicPrinciple)
    (notSettled :
      Not
        (context.framework.testElementGeodesicsSettleMassiveBodyUniversality
          context.framework.weakSlowRegime)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scope .paperScope (by rfl) scope
  have geodesicClaim :=
    atomClaim context .testGeodesic .testElementGeodesicPrinciple
      (by rfl) geodesic
  have assessmentClaim :=
    atomClaim context .massiveQuestionAssessment
      .massiveBodyQuestionAssessment (by rfl) notSettled
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScope, .stateTestGeodesic,
        .stateMassiveQuestionAssessment, .deriveMassiveQuestion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScope
        .scope (by decide) scopeClaim
    · exact certifyPremiseFreeStep context .stateTestGeodesic
        .testGeodesic (by decide) geodesicClaim
    · exact certifyPremiseFreeStep context .stateMassiveQuestionAssessment
        .massiveQuestionAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveMassiveQuestion
        [.scope, .testGeodesic, .massiveQuestionAssessment]
          .massiveQuestion (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .massiveQuestionAssessment] premises
          .scope .paperScope (by simp) (by rfl)
      have geodesicFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .massiveQuestionAssessment] premises
          .testGeodesic .testElementGeodesicPrinciple
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .massiveQuestionAssessment] premises
          .massiveQuestionAssessment .massiveBodyQuestionAssessment
            (by simp) (by rfl)
      exact atomClaim context .massiveQuestion .massiveBodyQuestionOpen
        (by rfl)
        (context.framework
          |>.geodesic_test_element_scope_keeps_massive_body_question_open
            scopeFromPremises geodesicFromPremises
              assessmentFromPremises)
  exact
    certifyIndependentRoute context .scope scopeRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem metric_probe_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope)
    (setup : context.framework.OperationalRatioSetup)
    (calculation : context.framework.GeneralMetricCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .metricProbe := by
  have setupClaim :=
    atomClaim context .operationalSetup .operationalRatioSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .metricCalculation .generalMetricCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom metricProbeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOperationalSetup, .supplyMetricCalculation, .deriveMetricProbe]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOperationalSetup
        .operationalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMetricCalculation
        .metricCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMetricProbe
        [.scope, .operationalSetup, .metricCalculation]
          .metricProbe (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scope, .operationalSetup, .metricCalculation] premises
          .scope .paperScope (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.scope, .operationalSetup, .metricCalculation] premises
          .operationalSetup .operationalRatioSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.scope, .operationalSetup, .metricCalculation] premises
          .metricCalculation .generalMetricCalculation (by simp) (by rfl)
      exact atomClaim context .metricProbe .metricProbeResult (by rfl)
        (context.framework
          |>.operational_mass_ratio_calibration_probes_new_metric_combination
            scopeFromPremises setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds metricProbeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.scope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact scopeCertificate
  exact
    certifyDependentRoute context .metricProbe metricProbeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem brans_dicke_appendix_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope)
    (metricCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .metricProbe)
    (calculation :
      context.framework.BransDickeCoefficientCalculation)
    (equationFortyFormula :
      context.framework.SelectedEquationFortyCoefficientFormulaAt)
    (equationFortyBridge :
      context.framework.EquationFortyFailureBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bransDickeAppendix := by
  have calculationClaim :=
    atomClaim context .bransDickeCalculation
      .bransDickeCoefficientCalculation (by rfl) calculation
  have equationFortyFormulaClaim :=
    atomClaim context .equationFortyFormula
      .equationFortyCoefficientFormula (by rfl) equationFortyFormula
  have equationFortyBridgeClaim :=
    atomClaim context .equationFortyBridge
      .equationFortyFailureBridge (by rfl) equationFortyBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom bransDickeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyBransDickeCalculation, .stateEquationFortyFormula,
        .stateEquationFortyFailureBridge, .deriveBransDickeFailure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyBransDickeCalculation
        .bransDickeCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateEquationFortyFormula
        .equationFortyFormula (by decide) equationFortyFormulaClaim
    · exact certifyPremiseFreeStep context
        .stateEquationFortyFailureBridge .equationFortyBridge
          (by decide) equationFortyBridgeClaim
    · apply certifyPremiseAwareStep context .deriveBransDickeFailure
        [.metricProbe, .bransDickeCalculation, .equationFortyFormula,
          .equationFortyBridge]
          .bransDickeFailure (by decide)
      intro premises
      have metricResultFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeCalculation, .equationFortyFormula,
          .equationFortyBridge] premises
          .metricProbe .metricProbeResult (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeCalculation, .equationFortyFormula,
          .equationFortyBridge] premises
          .bransDickeCalculation .bransDickeCoefficientCalculation
            (by simp) (by rfl)
      have equationFortyFormulaFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeCalculation, .equationFortyFormula,
          .equationFortyBridge] premises
          .equationFortyFormula .equationFortyCoefficientFormula
            (by simp) (by rfl)
      have equationFortyBridgeFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeCalculation, .equationFortyFormula,
          .equationFortyBridge] premises
          .equationFortyBridge .equationFortyFailureBridge
            (by simp) (by rfl)
      exact atomClaim context .bransDickeFailure
        .bransDickeCoefficientFailure (by rfl)
        (context.framework
          |>.appendix_calculation_exposes_brans_dicke_cancellation_failure
            metricResultFromPremises.2.1 calculationFromPremises
              equationFortyFormulaFromPremises
                equationFortyBridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds bransDickeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.metricProbe, .scope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact metricCertificate
    · exact scopeCertificate
  exact
    certifyDependentRoute context .bransDickeAppendix bransDickeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem stationary_two_body_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope)
    (metricCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .metricProbe)
    (bransDickeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bransDickeAppendix)
    (setup : context.framework.StationaryTwoBodySetup)
    (calculation :
      context.framework.StationaryTwoBodyAccelerationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryTwoBody := by
  have setupClaim :=
    atomClaim context .twoBodySetup .stationaryTwoBodySetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .twoBodyCalculation .stationaryTwoBodyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTwoBodySetup, .supplyTwoBodyCalculation,
        .deriveStationaryComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTwoBodySetup
        .twoBodySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTwoBodyCalculation
        .twoBodyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStationaryComparison
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation] .stationaryComparison (by decide)
      intro premises
      have metricResultFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation] premises
          .metricProbe .metricProbeResult (by simp) (by rfl)
      have bransDickeResultFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation] premises
          .bransDickeFailure .bransDickeCoefficientFailure
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation] premises
          .twoBodySetup .stationaryTwoBodySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation] premises
          .twoBodyCalculation .stationaryTwoBodyCalculation
            (by simp) (by rfl)
      exact atomClaim context .stationaryComparison
        .stationaryTheoryComparison (by rfl)
        (context.framework
          |>.stationary_two_body_calculation_separates_einstein_cancellation_from_brans_dicke_anomaly
            setupFromPremises metricResultFromPremises.2.2.1
              bransDickeResultFromPremises.1
                bransDickeResultFromPremises.2 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stationaryRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.scope, .metricProbe, .bransDickeAppendix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact scopeCertificate
    · exact metricCertificate
    · exact bransDickeCertificate
  exact
    certifyDependentRoute context .stationaryTwoBody stationaryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem brans_dicke_massive_body_violation_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope)
    (metricCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .metricProbe)
    (bransDickeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bransDickeAppendix)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryTwoBody)
    (responseSetup :
      context.framework.BransDickeSelfGravityResponseSetup)
    (freeFallScope :
      context.framework.BransDickeExtendedFreeFallScope)
    (responseCalculation :
      context.framework.BransDickeBodyResponseCalculation)
    (equationThreeFormula :
      context.framework.SelectedEquationThreeResponseFormulaAt)
    (freeFallBridge :
      context.framework
        |>.BransDickeResponseDifferenceRealizesSelectedFreeFallDifference) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bransDickeMassiveBodyViolation := by
  have responseSetupClaim :=
    atomClaim context .bransDickeResponseSetup .bransDickeResponseSetup
      (by rfl) responseSetup
  have freeFallScopeClaim :=
    atomClaim context .bransDickeFreeFallScope .bransDickeFreeFallScope
      (by rfl) freeFallScope
  have responseCalculationClaim :=
    atomClaim context .bransDickeResponseCalculation
      .bransDickeBodyResponseCalculation
        (by rfl) responseCalculation
  have equationThreeFormulaClaim :=
    atomClaim context .equationThreeFormula
      .equationThreeResponseFormula (by rfl) equationThreeFormula
  have responseBridgeClaim :=
    atomClaim context .bransDickeResponseBridge
      .bransDickeResponseDifferenceBridge (by rfl) freeFallBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom
        bransDickeMassiveBodyViolationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBransDickeResponseSetup,
        .stateBransDickeFreeFallScope,
        .supplyBransDickeResponseCalculation,
        .stateEquationThreeFormula,
        .stateBransDickeResponseBridge,
        .deriveBransDickeEquivalenceViolation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBransDickeResponseSetup
        .bransDickeResponseSetup (by decide) responseSetupClaim
    · exact certifyPremiseFreeStep context .stateBransDickeFreeFallScope
        .bransDickeFreeFallScope (by decide) freeFallScopeClaim
    · exact certifyPremiseFreeStep context
        .supplyBransDickeResponseCalculation
          .bransDickeResponseCalculation (by decide)
            responseCalculationClaim
    · exact certifyPremiseFreeStep context .stateEquationThreeFormula
        .equationThreeFormula (by decide) equationThreeFormulaClaim
    · exact certifyPremiseFreeStep context .stateBransDickeResponseBridge
        .bransDickeResponseBridge (by decide) responseBridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveBransDickeEquivalenceViolation
          [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
            .bransDickeResponseSetup, .bransDickeFreeFallScope,
            .bransDickeResponseCalculation, .equationThreeFormula,
            .bransDickeResponseBridge]
          .bransDickeEquivalenceViolation (by decide)
      intro premises
      have metricResultFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .metricProbe .metricProbeResult (by simp) (by rfl)
      have bransDickeResultFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .bransDickeFailure .bransDickeCoefficientFailure
            (by simp) (by rfl)
      have stationaryCalculationFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .twoBodyCalculation .stationaryTwoBodyCalculation
            (by simp) (by rfl)
      have responseSetupFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .bransDickeResponseSetup .bransDickeResponseSetup
            (by simp) (by rfl)
      have freeFallScopeFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .bransDickeFreeFallScope .bransDickeFreeFallScope
            (by simp) (by rfl)
      have responseCalculationFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .bransDickeResponseCalculation
            .bransDickeBodyResponseCalculation (by simp) (by rfl)
      have equationThreeFormulaFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .equationThreeFormula .equationThreeResponseFormula
            (by simp) (by rfl)
      have responseBridgeFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge]
          premises .bransDickeResponseBridge
            .bransDickeResponseDifferenceBridge (by simp) (by rfl)
      have violation :=
        context.framework
          |>.stationary_brans_dicke_response_realizes_extended_free_fall_violation
            responseSetupFromPremises freeFallScopeFromPremises
              metricResultFromPremises.2.2.1
                bransDickeResultFromPremises.1
                  bransDickeResultFromPremises.2
                    stationaryCalculationFromPremises
                      responseCalculationFromPremises
                        equationThreeFormulaFromPremises
                        responseBridgeFromPremises
      exact atomClaim context .bransDickeEquivalenceViolation
        .bransDickeExtendedFreeFallViolation (by rfl)
        (context.framework
          |>.witnessed_brans_dicke_mismatch_establishes_massive_body_equivalence_failure
            violation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          bransDickeMassiveBodyViolationRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.scope, .stationaryTwoBody, .metricProbe, .bransDickeAppendix]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact scopeCertificate
    · exact stationaryCertificate
    · exact metricCertificate
    · exact bransDickeCertificate
  exact
    certifyDependentRoute context .bransDickeMassiveBodyViolation
      bransDickeMassiveBodyViolationRoute
        (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem equilibrium_sphere_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope)
    (metricCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .metricProbe)
    (bransDickeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bransDickeAppendix)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryTwoBody)
    (setup : context.framework.EquilibriumGasSphereSetup)
    (calculation : context.framework.GasSphereVirialCalculation)
    (testRatioBridge :
      context.framework.TestElementGeodesicRealizesUnitRatio)
    (testTwoBodyAgreement :
      context.framework.unitRatioImpliesSelectedFreeFallAgreement
        context.framework.testBody context.framework.twoBodySystem
          context.framework.einsteinTheory context.framework.weakSlowRegime)
    (testSphereAgreement :
      context.framework.unitRatioImpliesSelectedFreeFallAgreement
        context.framework.testBody context.framework.gaseousSphere
          context.framework.einsteinTheory context.framework.weakSlowRegime)
    (freeFallBridge :
      context.framework.SelectedTestAndMassiveFreeFallBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumSphere := by
  have setupClaim :=
    atomClaim context .sphereSetup .gasSphereSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .sphereCalculation .gasSphereCalculation
      (by rfl) calculation
  have testRatioClaim :=
    atomClaim context .testUnitRatioBridge .testElementUnitRatioBridge
      (by rfl) testRatioBridge
  have testTwoBodyClaim :=
    atomClaim context .testTwoBodyBridge .testTwoBodyFreeFallBridge
      (by rfl) testTwoBodyAgreement
  have testSphereClaim :=
    atomClaim context .testSphereBridge .testSphereFreeFallBridge
      (by rfl) testSphereAgreement
  have selectedBridgeClaim :=
    atomClaim context .selectedFreeFallBridge .selectedFreeFallBridge
      (by rfl) freeFallBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom sphereRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSphereSetup, .supplySphereCalculation, .deriveSphereComparison,
        .stateTestUnitRatioBridge, .stateTestTwoBodyFreeFallBridge,
        .stateTestSphereFreeFallBridge, .stateSelectedFreeFallBridge,
        .deriveSelectedFreeFallAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSphereSetup
        .sphereSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySphereCalculation
        .sphereCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSphereComparison
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation]
          .sphereComparison (by decide)
      intro premises
      have metricResultFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation]
          premises .metricProbe .metricProbeResult (by simp) (by rfl)
      have bransDickeResultFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation]
          premises .bransDickeFailure .bransDickeCoefficientFailure
            (by simp) (by rfl)
      have twoBodySetupFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation]
          premises .twoBodySetup .stationaryTwoBodySetup
            (by simp) (by rfl)
      have twoBodyCalculationFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation]
          premises .twoBodyCalculation .stationaryTwoBodyCalculation
            (by simp) (by rfl)
      have sphereSetupFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation]
          premises .sphereSetup .gasSphereSetup (by simp) (by rfl)
      have sphereCalculationFromPremises := atomOfPremise context
        [.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation]
          premises .sphereCalculation .gasSphereCalculation
            (by simp) (by rfl)
      have stationaryInputs :=
        twoBodyCalculationFromPremises twoBodySetupFromPremises
          metricResultFromPremises.2.2.1 bransDickeResultFromPremises.1
      exact atomClaim context .sphereComparison .gasSphereTheoryComparison
        (by rfl)
        (context.framework
          |>.virial_reduction_yields_theory_discriminating_massive_sphere_test
            sphereSetupFromPremises metricResultFromPremises.2.2.1
              bransDickeResultFromPremises.1 stationaryInputs.1
                stationaryInputs.2.1 bransDickeResultFromPremises.2
                  sphereCalculationFromPremises)
    · exact certifyPremiseFreeStep context .stateTestUnitRatioBridge
        .testUnitRatioBridge (by decide) testRatioClaim
    · exact certifyPremiseFreeStep context .stateTestTwoBodyFreeFallBridge
        .testTwoBodyBridge (by decide) testTwoBodyClaim
    · exact certifyPremiseFreeStep context .stateTestSphereFreeFallBridge
        .testSphereBridge (by decide) testSphereClaim
    · exact certifyPremiseFreeStep context .stateSelectedFreeFallBridge
        .selectedFreeFallBridge (by decide) selectedBridgeClaim
    · apply certifyPremiseAwareStep context .deriveSelectedFreeFallAgreement
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          .selectedFreeFallAgreement (by decide)
      intro premises
      have paperScopeFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .scope .paperScope (by simp) (by rfl)
      have testGeodesicPrincipleFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .testGeodesic .testElementGeodesicPrinciple
            (by simp) (by rfl)
      have stationaryResultFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .stationaryComparison .stationaryTheoryComparison
            (by simp) (by rfl)
      have sphereResultFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .sphereComparison .gasSphereTheoryComparison
            (by simp) (by rfl)
      have testRatioFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .testUnitRatioBridge .testElementUnitRatioBridge
            (by simp) (by rfl)
      have testTwoBodyFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .testTwoBodyBridge .testTwoBodyFreeFallBridge
            (by simp) (by rfl)
      have testSphereFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .testSphereBridge .testSphereFreeFallBridge
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge]
          premises .selectedFreeFallBridge .selectedFreeFallBridge
            (by simp) (by rfl)
      have testGeodesic :=
        testGeodesicPrincipleFromPremises paperScopeFromPremises.2.2.2.1
          context.framework.einsteinTheory paperScopeFromPremises.1
      exact atomClaim context .selectedFreeFallAgreement
        .selectedTestMassiveFreeFallAgreement (by rfl)
        (context.framework
          |>.stationary_einstein_results_realize_selected_test_and_massive_free_fall_comparisons
            testGeodesic testRatioFromPremises
              stationaryResultFromPremises.1 sphereResultFromPremises.2.1
                testTwoBodyFromPremises testSphereFromPremises
                  bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sphereRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.metricProbe, .bransDickeAppendix, .stationaryTwoBody, .scope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact metricCertificate
    · exact bransDickeCertificate
    · exact stationaryCertificate
    · exact scopeCertificate
  exact
    certifyDependentRoute context .equilibriumSphere sphereRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nonstationary_systems_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope)
    (setup : context.framework.NonstationarySetup)
    (calculation : context.framework.NonstationaryAccelerationCalculation)
    (unresolved : context.framework.CoordinateInterpretationRemainsOpen) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonstationarySystems := by
  have setupClaim :=
    atomClaim context .nonstationarySetup .nonstationarySetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .nonstationaryCalculation .nonstationaryCalculation
      (by rfl) calculation
  have assessmentClaim :=
    atomClaim context .coordinateAssessment
      .coordinateInterpretationAssessment (by rfl) unresolved
  have stepsSound :
      argument.StepsSound context.interpretAtom nonstationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNonstationarySetup, .supplyNonstationaryCalculation,
        .deriveOscillatoryResult, .stateCoordinateAssessment,
        .retainCoordinateScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNonstationarySetup
        .nonstationarySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNonstationaryCalculation
        .nonstationaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveOscillatoryResult
        [.scope, .nonstationarySetup, .nonstationaryCalculation]
          .oscillatoryResult (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scope, .nonstationarySetup, .nonstationaryCalculation]
          premises .scope .paperScope (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.scope, .nonstationarySetup, .nonstationaryCalculation]
          premises .nonstationarySetup .nonstationarySetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.scope, .nonstationarySetup, .nonstationaryCalculation]
          premises .nonstationaryCalculation .nonstationaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .oscillatoryResult .oscillatoryZeroAverage
        (by rfl)
        (context.framework
          |>.nonstationary_systems_retain_oscillatory_terms_with_zero_period_average
            scopeFromPremises setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateCoordinateAssessment
        .coordinateAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .retainCoordinateScope
        [.oscillatoryResult, .coordinateAssessment]
          .coordinateScope (by decide)
      intro premises
      have resultFromPremises := atomOfPremise context
        [.oscillatoryResult, .coordinateAssessment] premises
          .oscillatoryResult .oscillatoryZeroAverage
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.oscillatoryResult, .coordinateAssessment] premises
          .coordinateAssessment .coordinateInterpretationAssessment
            (by simp) (by rfl)
      exact atomClaim context .coordinateScope .coordinateInterpretationOpen
        (by rfl)
        (context.framework
          |>.oscillatory_result_retains_coordinate_interpretation_obligation
            resultFromPremises assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nonstationaryRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.scope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact scopeCertificate
  exact
    certifyDependentRoute context .nonstationarySystems nonstationaryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope)
    (metricCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .metricProbe)
    (bransDickeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bransDickeAppendix)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryTwoBody)
    (bransDickeViolationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bransDickeMassiveBodyViolation)
    (sphereCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumSphere)
    (nonstationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonstationarySystems) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | scope => exact scopeCertificate
  | metricProbe => exact metricCertificate
  | bransDickeAppendix => exact bransDickeCertificate
  | stationaryTwoBody => exact stationaryCertificate
  | bransDickeMassiveBodyViolation =>
      exact bransDickeViolationCertificate
  | equilibriumSphere => exact sphereCertificate
  | nonstationarySystems => exact nonstationaryCertificate

end SemanticContext

end PhysicsLogic.Papers.Nordtvedt1968
