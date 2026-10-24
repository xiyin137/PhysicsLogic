import PhysicsLogic.Papers.Bell1964.Coverage
import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bell's 1964 Argument

The hand-written dependency and epistemic ledgers distinguish Bell's exact
local-hidden-variable contradiction, the separate robust approximation
argument, the conditional Lorentz conclusion, and the author's tentative
limited-validity alternative. The physical countermodel matrix prevents
operational availability, actual hidden-response realization, instantaneous
influence, and established quantum failure from being inferred merely from
neighboring claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bell1964

open PhysicsLogic.Logic
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.EpistemicStatus

namespace Fidelity

universe u v w x y p q

/-- Source-ordered prerequisites of Bell's exact 1964 contradiction. -/
def exactNoGoDependencySteps : List StepId :=
  [
    .concludeExactIncompatibility,
    .defineLocalCorrelation,
    .defineBinaryOutcomeFunctions,
    .encodeLocalOutcomeDependence,
    .inferPredeterminedOutcomes,
    .statePerfectAnticorrelation,
    .stateLocalityHypothesis,
    .inferPerfectPredictability,
    .stateMatchingMeasurementAvailability,
    .specifyExperiment,
    .formulatePredeterminationInference,
    .statePredeterminedResponseRealization,
    .normalizeHiddenDistribution,
    .requireStatisticalAgreement,
    .inferMoreCompleteSpecification,
    .stateWavefunctionLimitation,
    .deriveBellInequality,
    .rewriteCorrelation,
    .inferOutcomeOpposition,
    .specializeSameSettingCorrelation,
    .stateSingletQuantumCorrelation,
    .stateHiddenAverageLaws,
    .evaluateQuantumViolation
  ]

/-- The separate approximation route has its own discharged supposition. -/
def robustNoGoDependencySteps : List StepId :=
  [
    .concludeNonapproximability,
    .introduceAveragedCorrelations,
    .defineLocalCorrelation,
    .defineBinaryOutcomeFunctions,
    .encodeLocalOutcomeDependence,
    .inferPredeterminedOutcomes,
    .statePerfectAnticorrelation,
    .stateLocalityHypothesis,
    .inferPerfectPredictability,
    .stateMatchingMeasurementAvailability,
    .specifyExperiment,
    .formulatePredeterminationInference,
    .statePredeterminedResponseRealization,
    .normalizeHiddenDistribution,
    .stateSingletQuantumCorrelation,
    .deriveApproximationLowerBound,
    .deriveAveragedEstimate
  ]

/-- The physical Lorentz conclusion explicitly inherits the exact no-go. -/
def lorentzConsequenceDependencySteps : List StepId :=
  [
    .inferLorentzIncompatibility,
    .inferRemoteInfluence,
    .concludeExactIncompatibility,
    .defineLocalCorrelation,
    .defineBinaryOutcomeFunctions,
    .encodeLocalOutcomeDependence,
    .inferPredeterminedOutcomes,
    .statePerfectAnticorrelation,
    .stateLocalityHypothesis,
    .inferPerfectPredictability,
    .stateMatchingMeasurementAvailability,
    .specifyExperiment,
    .formulatePredeterminationInference,
    .statePredeterminedResponseRealization,
    .normalizeHiddenDistribution,
    .requireStatisticalAgreement,
    .inferMoreCompleteSpecification,
    .stateWavefunctionLimitation,
    .deriveBellInequality,
    .rewriteCorrelation,
    .inferOutcomeOpposition,
    .specializeSameSettingCorrelation,
    .stateSingletQuantumCorrelation,
    .stateHiddenAverageLaws,
    .evaluateQuantumViolation,
    .stateDeterministicSupplementCondition,
    .inferInstantaneousInfluence,
    .stateLorentzCausalDirectionCriterion
  ]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [
    { claim := .exactIncompatibility,
      expectedSteps := exactNoGoDependencySteps },
    { claim := .arbitraryCloseApproximationImpossible,
      expectedSteps := robustNoGoDependencySteps },
    { claim := .lorentzIncompatibility,
      expectedSteps := lorentzConsequenceDependencySteps },
    { claim := .limitedValidityCaveat,
      expectedSteps := [.recordLimitedValidityCaveat] },
    { claim := .isotropicProductMixtureComparison,
      expectedSteps := [.calculateIsotropicProductMixture] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [
    { claim := .exactIncompatibility,
      expectedStatuses :=
        [.logicalRule, .definition, .paperDerivation, .importedResult,
          .physicalPrinciple, .deferredCalculation] },
    { claim := .arbitraryCloseApproximationImpossible,
      expectedStatuses :=
        [.logicalRule, .definition, .paperDerivation, .importedResult,
          .physicalPrinciple, .deferredCalculation] },
    { claim := .lorentzIncompatibility,
      expectedStatuses :=
        [.paperDerivation, .logicalRule, .definition, .importedResult,
          .physicalPrinciple, .deferredCalculation] },
    { claim := .limitedValidityCaveat,
      expectedStatuses := [.interpretiveInference] },
    { claim := .isotropicProductMixtureComparison,
      expectedStatuses := [.paperDerivation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [
    { route := .eprFormulation, expectedRoutes := [] },
    { route := .singleParticleConstruction, expectedRoutes := [] },
    { route := .scopeIllustrations,
      expectedRoutes := [.exactContradiction, .singleParticleConstruction] },
    { route := .exactContradiction,
      expectedRoutes := [.eprFormulation] },
    { route := .robustNonapproximability,
      expectedRoutes := [.eprFormulation] },
    { route := .higherDimensionalGeneralization,
      expectedRoutes := [.exactContradiction] },
    { route := .physicalConclusion,
      expectedRoutes := [.exactContradiction] },
    { route := .limitedValidityAlternative, expectedRoutes := [] }
  ]

inductive BoundaryId where
  | tentativeAlternativeNotActualFailure
  | calibrationNotHemisphereAverage
  | perfectAnticorrelationNotOperationalPrediction
  | abstractPredeterminationNotCandidateRealization
  | responseFunctionsNotInhabitedHiddenState
  | responseFunctionsNotInhabitedSettings
  | singleSettingNotAlternativePredetermination
  | distantInfluenceNotInstantaneousInfluence
  | positiveScalesNotEquationTwentyTwoLowerBound
  | equalMarginalsNotEqualSpinCorrelations
  | isotropicProductMixtureNotPerfectAnticorrelation
deriving DecidableEq, Repr

open PhysicsLogic.Framework.FiniteQuantumState

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .tentativeAlternativeNotActualFailure =>
      PaperFidelity.Separates
        (∃ (possibility : PossibilityStatusContext Prop Unit)
            (establishment : EstablishmentStatusContext Prop Unit),
          BellFramework.LimitedValidityAlternativeIsTentative
            possibility establishment () True)
        (BellFramework.LimitedValidityEscape True)
  | .calibrationNotHemisphereAverage =>
      PaperFidelity.Separates
        (∃ data : SingleSpinIllustrationData,
          BellFramework.SingleSpinIllustrationData.HasRotationCalibration data)
        (∀ data : SingleSpinIllustrationData,
          BellFramework.SingleSpinIllustrationData.HasRotationCalibration data →
            BellFramework.SingleSpinIllustrationData.ReproducesPureSpinExpectation data)
  | .perfectAnticorrelationNotOperationalPrediction =>
      PaperFidelity.Separates
        BellFramework.Countermodels.HasPerfectReferenceAnticorrelation
        (∀ reality :
          RealityCriterionContext
            Bool (MatchingSpinMeasurement Bool) BellCorrelationStage,
          BellFramework.EveryChosenRemoteSpinResultPredictable reality)
  | .abstractPredeterminationNotCandidateRealization =>
      PaperFidelity.Separates
        (BellFramework.PredeterminedLocalResponses Bool Unit)
        (∀ candidate : BipartiteResponses Bool Unit,
          ∃ responses : LocalResponses Bool Unit,
            ∀ leftSetting rightSetting hiddenState,
              candidate.left leftSetting rightSetting hiddenState =
                  responses.left leftSetting hiddenState ∧
                candidate.right leftSetting rightSetting hiddenState =
                  responses.right rightSetting hiddenState)
  | .responseFunctionsNotInhabitedHiddenState =>
      PaperFidelity.Separates
        (Nonempty (LocalResponses Bool Empty))
        (BellFramework.PredeterminedLocalResponses Bool Empty)
  | .responseFunctionsNotInhabitedSettings =>
      PaperFidelity.Separates
        (Nonempty (LocalResponses Empty Unit))
        (BellFramework.PredeterminedLocalResponses Empty Unit)
  | .singleSettingNotAlternativePredetermination =>
      PaperFidelity.Separates
        (Nonempty (LocalResponses Unit Unit))
        (BellFramework.PredeterminedLocalResponses Unit Unit)
  | .distantInfluenceNotInstantaneousInfluence =>
      PaperFidelity.Separates
        (BellFramework.Countermodels.SignalCanReachBy 2 1 2)
        (BellFramework.Countermodels.SignalCanReachBy 2 1 0)
  | .positiveScalesNotEquationTwentyTwoLowerBound =>
      PaperFidelity.Separates
        ((0 : Real) < 1 / 100 ∧ (0 : Real) < 1 / 100)
        (BellFramework.PaperDirectionApproximationLowerBound
          (1 / 100) (1 / 100))
  | .equalMarginalsNotEqualSpinCorrelations =>
      PaperFidelity.Separates
        (IsDensity FiniteSpinPair.isotropicState /\
          Separable FiniteSpinPair.isotropicState /\ IsPure singlet /\
          partialTraceRight FiniteSpinPair.isotropicState = partialTraceRight singlet /\
          partialTraceLeft FiniteSpinPair.isotropicState = partialTraceLeft singlet)
        (FiniteSpinPair.correlation FiniteSpinPair.isotropicState
            FiniteSpinPair.zDirection FiniteSpinPair.zDirection =
          FiniteSpinPair.correlation singlet
            FiniteSpinPair.zDirection FiniteSpinPair.zDirection)
  | .isotropicProductMixtureNotPerfectAnticorrelation =>
      PaperFidelity.Separates
        (FiniteSpinPair.SourceEquationElevenAt /\ FiniteSpinPair.zDirection.IsUnit)
        (FiniteSpinPair.correlation FiniteSpinPair.isotropicState
          FiniteSpinPair.zDirection FiniteSpinPair.zDirection = -1)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | tentativeAlternativeNotActualFailure =>
      rcases
          BellFramework.Countermodels.tentative_limited_validity_does_not_assert_actual_failure with
        ⟨tentative, notFailure⟩
      exact ⟨⟨_, _, tentative⟩, notFailure⟩
  | calibrationNotHemisphereAverage =>
      rcases
          BellFramework.Countermodels.rotation_calibration_without_hemisphere_average_does_not_supply_expectation with
        ⟨data, calibration, notExpectation⟩
      exact ⟨⟨data, calibration⟩, fun universal =>
        notExpectation (universal data calibration)⟩
  | perfectAnticorrelationNotOperationalPrediction =>
      rcases
          BellFramework.Countermodels.perfect_anticorrelation_alone_does_not_supply_operational_predictability with
        ⟨perfect, _notAvailable, notPredictable⟩
      exact ⟨perfect, fun universal => notPredictable (universal _)⟩
  | abstractPredeterminationNotCandidateRealization =>
      rcases
          BellFramework.Countermodels.predetermined_responses_do_not_realize_an_arbitrary_candidate_model with
        ⟨predetermined, notRealized⟩
      exact ⟨predetermined, fun universal => notRealized (universal _)⟩
  | responseFunctionsNotInhabitedHiddenState =>
      exact
        BellFramework.Countermodels.empty_hidden_state_response_functions_do_not_establish_predetermination
  | responseFunctionsNotInhabitedSettings =>
      exact
        BellFramework.Countermodels.empty_setting_response_functions_do_not_establish_predetermination
  | singleSettingNotAlternativePredetermination =>
      exact
        BellFramework.Countermodels.singleton_setting_response_functions_do_not_establish_predetermination
  | distantInfluenceNotInstantaneousInfluence =>
      exact
        BellFramework.Countermodels.distant_influence_does_not_by_itself_imply_instantaneous_propagation
  | positiveScalesNotEquationTwentyTwoLowerBound =>
      rcases
          BellFramework.Countermodels.positive_scales_do_not_establish_equation_twenty_two_lower_bound with
        ⟨positiveWindow, positiveError, notLowerBound⟩
      exact ⟨⟨positiveWindow, positiveError⟩, notLowerBound⟩
  | equalMarginalsNotEqualSpinCorrelations =>
      obtain ⟨density, separable, pure, _entangled, left, right, mixed, singletValue⟩ :=
        FiniteSpinPair.equal_local_states_do_not_fix_singlet_correlations
      refine ⟨⟨density, separable, pure, left, right⟩, ?_⟩
      rw [mixed, singletValue]
      norm_num
  | isotropicProductMixtureNotPerfectAnticorrelation =>
      refine ⟨⟨FiniteSpinPair.source_equation_eleven_is_realized,
        by norm_num [FiniteSpinPair.zDirection, SpinDirection.IsUnit,
          SpinDirection.normSquared, SpinDirection.dot]⟩, ?_⟩
      rw [FiniteSpinPair.actual_isotropic_product_mixture_is_equation_eleven]
      norm_num [FiniteSpinPair.zDirection, SpinDirection.dot]

/--
Each Bell route remains an explicit premise. The EPR route is scoped to
its locality hypothesis, rather than asserted alongside its eventual refutation.
This scoped certificate is not an unconditional certificate of all route outputs.
-/
theorem fidelity_certificate
    {Setting : Type u} {HiddenState : Type v} {Model : Type w}
    {Value : Type x} {Error : Type y}
    {HigherState : Type p} {HigherObservable : Type q}
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (epr :
      context.operationalLocality →
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .eprFormulation)
    (singleParticle :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singleParticleConstruction)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeIllustrations)
    (exact :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactContradiction)
    (robust :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .robustNonapproximability)
    (higherDimensional :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherDimensionalGeneralization)
    (physical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalConclusion)
    (limitedValidity :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .limitedValidityAlternative) :
    PaperFidelity.staticChecks routedArgument
        claimDependencyLedger claimEpistemicLedger routeDependencyLedger = true ∧
      (∀ route ∈ routedArgument.routes,
        if route.id = .eprFormulation then
          context.operationalLocality →
            routedArgument.RouteSemanticallyCertified context.interpretAtom route.id
        else routedArgument.RouteSemanticallyCertified context.interpretAtom route.id) ∧
      PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact
    context.route_semantic_realization_is_exhaustive
      epr singleParticle scope exact robust higherDimensional physical
        limitedValidity route.id

open MeasureTheory in
/-- Integral-level readback of equations (1)-(3) and the exact common-law exclusion. -/
theorem normalized_local_response_integral_cannot_equal_unit_direction_singlet
    {HiddenState : Type u} [MeasurableSpace HiddenState]
    (distribution : Measure HiddenState)
    (responses : LocalResponses CommonProbabilityLaw.UnitSetting HiddenState)
    (normalized : distribution Set.univ = 1)
    (measurable : ∀ setting,
      AEStronglyMeasurable (fun state => BellFramework.singleSpinOutcomeValue (responses.left setting state)) distribution ∧
      AEStronglyMeasurable (fun state => BellFramework.singleSpinOutcomeValue (responses.right setting state)) distribution) :
    ¬(∀ a b, (∫ state, BellFramework.singleSpinOutcomeValue (responses.left a state) *
      BellFramework.singleSpinOutcomeValue (responses.right b state) ∂distribution) = -(a.val.dot b.val)) := by
  exact CommonProbabilityLaw.no_common_probability_law_reproduces_singlet
    { distribution := distribution, responses := responses } normalized measurable

end Fidelity

namespace SemanticContext

universe u v w x y p q

theorem certified_scope_comparison_retains_original_equation_eleven
    {Setting : Type u} {HiddenState : Type v} {Model : Type w}
    {Value : Type x} {Error : Type y}
    {HigherState : Type p} {HigherObservable : Type q}
    (context : SemanticContext Setting HiddenState Model Value Error
      HigherState HigherObservable)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeIllustrations) :
    FiniteSpinPair.SourceEquationElevenAt :=
  routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .scopeIllustrations .isotropicProductMixtureComparison
    (.atom .isotropicProductMixtureCorrelationEq11) certificate
    (by change ClaimId.isotropicProductMixtureComparison ∈ scopeIllustrationsRoute.outputs; decide)
    (by rfl)

end SemanticContext

end PhysicsLogic.Papers.Bell1964
