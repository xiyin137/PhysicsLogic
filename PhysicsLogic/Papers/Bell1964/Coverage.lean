import PhysicsLogic.Papers.Bell1964
import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw
import PhysicsLogic.Papers.Bell1964.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bell 1964

Every atom in the auxiliary source map receives a proposition in the primary
Bell semantics or in an explicit paper-local context.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bell1964

open PhysicsLogic.Logic
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.EpistemicStatus

universe u v w x y p q

structure BellExperimentSituation where
  Experiment : Type
  selectedExperiment : Experiment
  separatedSingletExperimentAt : Experiment → Prop
  operationalLocalityAt : Experiment → Prop
  quantumPredictionsRemainValidDuringParticleFlightAt : Experiment → Prop
  fastSettingExperimentSupportsQuantumPredictionsAt : Experiment → Prop
  limitedValidityPossibility : PossibilityStatusContext Prop Experiment
  limitedValidityEstablishment : EstablishmentStatusContext Prop Experiment

structure BellCompletionSituation where
  Description : Type
  selectedDescription : Description
  wavefunctionDeterminesIndividualOutcomesAt : Description → Prop
  moreCompleteStateSpecificationExistsAt : Description → Prop
  hiddenParameterIsGeneralEnoughAt : Description → Prop

structure BellApproximationSituation
    (Setting : Type u) (Value : Type x) (Error : Type y) where
  selectedAnalysis :
    BellFramework.AveragedSettingAnalysis Setting Value Error

structure SemanticContext
    (Setting : Type u) (HiddenState : Type v) (Model : Type w)
    (Value : Type x) (Error : Type y)
    (HigherState : Type p) (HigherObservable : Type q) where
  framework : BellFramework Setting HiddenState Model Value Error
  candidateModel : Model
  higherScenario :
    BellFramework.HigherDimensionalScenario
      HigherState HigherObservable

  experimentSituation : BellExperimentSituation
  completionSituation : BellCompletionSituation
  approximationSituation :
    BellApproximationSituation Setting Value Error
  remotePredictionReality :
    RealityCriterionContext
      Setting (MatchingSpinMeasurement Setting) BellCorrelationStage
  matchingMeasurementAvailable : MatchingSpinMeasurement Setting → Prop

namespace SemanticContext

variable
  {Setting : Type u} {HiddenState : Type v} {Model : Type w}
  {Value : Type x} {Error : Type y}
  {HigherState : Type p} {HigherObservable : Type q}

def separatedSingletExperiment
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.experimentSituation.separatedSingletExperimentAt
    context.experimentSituation.selectedExperiment

def operationalLocality
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.experimentSituation.operationalLocalityAt
    context.experimentSituation.selectedExperiment

def wavefunctionDeterminesIndividualOutcomes
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.completionSituation.wavefunctionDeterminesIndividualOutcomesAt
    context.completionSituation.selectedDescription

def moreCompleteStateSpecificationExists
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.completionSituation.moreCompleteStateSpecificationExistsAt
    context.completionSituation.selectedDescription

def hiddenParameterIsGeneralEnough
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.completionSituation.hiddenParameterIsGeneralEnoughAt
    context.completionSituation.selectedDescription

def averagedSettingAnalysis
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) :
    BellFramework.AveragedSettingAnalysis Setting Value Error :=
  context.approximationSituation.selectedAnalysis

def averagedSettingCorrelationsAreDefined
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.framework.AveragedCorrelationConstructionAt
    context.candidateModel context.averagedSettingAnalysis

def averagedApproximationEstimateHolds
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.framework.AveragedApproximationEstimateAt
    context.candidateModel context.averagedSettingAnalysis

def selectedApproximationGap
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  context.framework.SelectedApproximationGapAt
    context.averagedSettingAnalysis

def quantumPredictionsRemainValidDuringParticleFlight
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  BellExperimentSituation.quantumPredictionsRemainValidDuringParticleFlightAt
    context.experimentSituation context.experimentSituation.selectedExperiment

def fastSettingExperimentSupportsQuantumPredictions
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  BellExperimentSituation.fastSettingExperimentSupportsQuantumPredictionsAt
    context.experimentSituation context.experimentSituation.selectedExperiment

def tentativeLimitedValidityAlternative
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) : Prop :=
  BellFramework.LimitedValidityAlternativeIsTentative
    context.experimentSituation.limitedValidityPossibility
    context.experimentSituation.limitedValidityEstablishment
    context.experimentSituation.selectedExperiment
    context.quantumPredictionsRemainValidDuringParticleFlight

def accountExists
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) :
    ScopeCase → Prop
  | .singleSpinMeasurements =>
      context.framework.HasSingleParticleHiddenVariableAccount
  | .selectedBipartiteCorrelations =>
      context.framework.HasRestrictedBipartiteLocalAccount
  | .fullSingletCorrelationWithDistantSettingDependence =>
      context.framework.HasNonlocalSingletCorrelationAccount

def interpretAtom
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) :
    Atom → Prop
  | .separatedSpinSingletExperiment =>
      context.separatedSingletExperiment
  | .equalSettingOutcomesPerfectlyAnticorrelated =>
      context.framework.QuantumPerfectAnticorrelation
  | .sameComponentMeasurementAvailableForEveryChosenDirection =>
      BellFramework.MatchingSpinMeasurementsAvailable
        context.matchingMeasurementAvailable
  | .distantMagnetOrientationDoesNotAffectLocalResult =>
      context.operationalLocality
  | .anyChosenRemoteSpinResultPredictableInAdvance =>
      BellFramework.EveryChosenRemoteSpinResultPredictable
        context.remotePredictionReality
  | .allPossibleSpinComponentResultsPredetermined =>
      BellFramework.PredeterminedLocalResponses Setting HiddenState
  | .wavefunctionDoesNotDetermineIndividualResult =>
      ¬context.wavefunctionDeterminesIndividualOutcomes
  | .moreCompleteStateSpecificationPossible =>
      context.moreCompleteStateSpecificationExists
  | .hiddenParameterMayBeArbitraryCollection =>
      context.hiddenParameterIsGeneralEnough
  | .outcomeFunctionsTakeValuesPlusOrMinusOne =>
      context.framework.ResponsesAreDichotomic context.candidateModel
  | .candidateModelRealizesEPRPredeterminedResponses =>
      context.framework.EPRPredeterminedResponsesRealizeLocalModel
        context.candidateModel context.operationalLocality
  | .eachOutcomeDependsOnlyOnLocalSettingAndHiddenState =>
      context.framework.ResponsesUseOnlyLocalSettingAndHiddenState
        context.candidateModel
  | .hiddenStateDistributionNormalized =>
      context.framework.hiddenStateDistributionIsNormalized
        context.candidateModel
  | .correlationHasLocalHiddenVariableFormEq2 =>
      context.framework.HasLocalCorrelationForm context.candidateModel
  | .singletCorrelationEqualsNegativeDotProductEq3 =>
      context.framework.QuantumSingletCorrelationFormula
  | .completionRetainsQuantumCorrelationPrediction =>
      context.framework.ReproducesQuantumCorrelation context.candidateModel
  | .singleParticlePureSpinGeometry =>
      BellFramework.SingleSpinIllustrationData.HasPolarizedPureSpinGeometry
        (context.framework.singleParticleIllustration context.candidateModel)
  | .singleParticleUniformHemisphereLaw =>
      BellFramework.SingleSpinIllustrationData.HasUniformPolarizedHemisphereLaw
        (context.framework.singleParticleIllustration context.candidateModel)
  | .singleParticleRotatedSignResponseEq4 =>
      BellFramework.SingleSpinIllustrationData.ResponseUsesRotatedSignAwayFromBoundary
        (context.framework.singleParticleIllustration context.candidateModel)
  | .singleParticleBoundaryHasZeroWeight =>
      BellFramework.SingleSpinIllustrationData.BoundaryHasZeroAverageWeight
        (context.framework.singleParticleIllustration context.candidateModel)
  | .singleParticleHemisphereAverageEq5 =>
      BellFramework.SingleSpinIllustrationData.HasHemisphereSignAverage
        (context.framework.singleParticleIllustration context.candidateModel)
  | .singleParticleRotationCalibrationEq6 =>
      BellFramework.SingleSpinIllustrationData.HasRotationCalibration
        (context.framework.singleParticleIllustration context.candidateModel)
  | .singleParticleQuantumExpectationEq7 =>
      BellFramework.SingleSpinIllustrationData.ReproducesPureSpinExpectation
        (context.framework.singleParticleIllustration context.candidateModel)
  | .isotropicProductMixtureCorrelationEq11 =>
      FiniteSpinPair.SourceEquationElevenAt
  | .hiddenVariableAccountExists scope => context.accountExists scope
  | .hiddenVariablesAloneAreNotExcluded =>
      BellFramework.HiddenVariableAccountsRemainPossible Model
  | .localityIsEssentialDifficulty =>
      context.framework.HasNonlocalSingletCorrelationAccount ∧
        ¬context.framework.HasExactLocalRepresentation
  | .sameSettingSingletCorrelationEqualsMinusOne =>
      context.framework.QuantumPerfectAnticorrelation
  | .oppositeOutcomesAlmostEverywhereEq13 =>
      context.framework.HasOppositeLocalResponses context.candidateModel
  | .correlationRewrittenUsingOneOutcomeFunctionEq14 =>
      context.framework.HasSingleResponseCorrelationForm
        context.candidateModel
  | .singleResponseAverageObeysNormalizedPositiveLinearity =>
      context.framework.SingleResponseFormHasAverageRepresentation
  | .bellInequalityEq15 =>
      BellFramework.SatisfiesBell1964Inequality
        context.framework.order
        (context.framework.modelCorrelation context.candidateModel)
  | .singletCorrelationViolatesBellInequality =>
      BellFramework.ViolatesBell1964Inequality
        context.framework.order context.framework.quantumCorrelation
  | .exactLocalHiddenVariableRepresentationExists =>
      context.framework.HasExactLocalRepresentation
  | .averagedSettingCorrelationsIntroduced =>
      context.averagedSettingCorrelationsAreDefined
  | .uniformlyAccurateLocalApproximationExists =>
      context.framework.HasArbitrarilyAccurateLocalApproximation
  | .averagedApproximationEstimateEqs18To21 =>
      context.averagedApproximationEstimateHolds
  | .approximationErrorLowerBoundEq22 =>
      context.selectedApproximationGap
  | .arbitrarilyCloseLocalApproximationExists =>
      context.framework.HasArbitrarilyAccurateLocalApproximation
  | .everyCompleteHermitianOperatorIsObservable =>
      context.higherScenario.CompleteHermitianOperatorsAreObservable
  | .higherDimensionalSystemsContainAnalogousTwoDimensionalSubspaces =>
      context.higherScenario.HasBellSubscenario
  | .separablePredeterminationCompatibleWithAllQuantumStates =>
      ∀ state,
        context.higherScenario.separablePredeterminationCompatible state
  | .deterministicSupplementReproducesQuantumCorrelations =>
      context.framework.DeterministicSupplementReproducesQuantumCorrelations
        context.candidateModel
  | .distantSettingCanInfluenceRemoteReading =>
      context.framework.DistantSettingInfluencesRemoteOutcome
        context.candidateModel
  | .influenceMustPropagateInstantaneously =>
      context.framework.InfluenceIsInstantaneous context.candidateModel
  | .lorentzInvariantInfluencePreservesCausalDirection =>
      context.framework.LorentzInvariantInfluencePreservesCausalDirection
  | .supplementedTheoryIsLorentzInvariant =>
      context.framework.lorentzInvariant context.candidateModel
  | .quantumPredictionsMayHaveLimitedValidity =>
      context.tentativeLimitedValidityAlternative
  | .fastSettingChangeExperimentIsCrucial =>
      BellFramework.FastSettingExperimentTestsLimitedValidity
        context.fastSettingExperimentSupportsQuantumPredictions
        context.quantumPredictionsRemainValidDuringParticleFlight

def interpretFormula
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- Bell's EPR setup is hypothetical under locality. Its reproducing local
candidate is not a certified predecessor fact after the exact no-go. -/
theorem epr_formulation_route_is_semantically_realized
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (experiment : context.separatedSingletExperiment)
    (quantumPerfect : context.framework.QuantumPerfectAnticorrelation)
    (experimentProvidesMatchingMeasurements :
      BellFramework.ExperimentProvidesMatchingSpinMeasurements
        context.separatedSingletExperiment
          context.matchingMeasurementAvailable)
    (eprPrinciple :
      BellFramework.EPRPredeterminationPrinciple
        Setting HiddenState
          (BellFramework.EveryChosenRemoteSpinResultPredictable
            context.remotePredictionReality)
          context.operationalLocality)
    (predictabilityPrinciple :
      context.framework.PerfectAnticorrelationGivesPredictability
        context.remotePredictionReality
          context.matchingMeasurementAvailable)
    (wavefunctionLimitation :
      ¬context.wavefunctionDeterminesIndividualOutcomes)
    (completionPrinciple :
      BellFramework.PredeterminationRequiresMoreCompleteState
        Setting HiddenState context.wavefunctionDeterminesIndividualOutcomes
          context.moreCompleteStateSpecificationExists)
    (hiddenParameterGeneral : context.hiddenParameterIsGeneralEnough)
    (predeterminedResponseRealization :
      context.framework.EPRPredeterminedResponsesRealizeLocalModel
        context.candidateModel context.operationalLocality)
    (normalization :
      context.framework.hiddenStateDistributionIsNormalized
        context.candidateModel)
    (correlationDefinition :
      context.framework.LocalCorrelationDefinitionPrinciple
        context.candidateModel)
    (singletCorrelation :
      context.framework.QuantumSingletCorrelationFormula)
    (agreementPrinciple :
      context.framework.CompletionRetainsQuantumCorrelationsPrinciple
        context.candidateModel
          context.moreCompleteStateSpecificationExists) :
    context.operationalLocality → routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprFormulation := by
  intro locality
  have matchingMeasurements :=
    BellFramework.matching_measurements_available_in_experiment
      context.matchingMeasurementAvailable
        experimentProvidesMatchingMeasurements experiment
  have predictable :=
    BellFramework.matching_measurement_and_anticorrelation_give_predictability
      context.framework context.remotePredictionReality
        context.matchingMeasurementAvailable predictabilityPrinciple
          quantumPerfect matchingMeasurements
  have predetermined :=
    BellFramework.epr_predetermination
      eprPrinciple predictable locality
  have moreComplete :=
    BellFramework.epr_requires_more_complete_state_specification
      eprPrinciple predictable locality wavefunctionLimitation
        completionPrinciple
  have dichotomic :=
    BellFramework.model_responses_are_dichotomic
      context.framework context.candidateModel
  have localFunctionalForm :=
    BellFramework.epr_predetermination_realized_by_candidate_model_is_local
      context.framework context.candidateModel eprPrinciple predictable
        locality dichotomic predeterminedResponseRealization
  have localCorrelation :=
    correlationDefinition dichotomic localFunctionalForm normalization
  have agreement := agreementPrinciple moreComplete
  have experimentClaim :
      argument.ClaimHolds context.interpretAtom .experimentSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .experimentSetup
        (.atom .separatedSpinSingletExperiment)
        (by rfl) experiment
  have perfectClaim :
      argument.ClaimHolds context.interpretAtom .perfectAnticorrelation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .perfectAnticorrelation
        (.atom .equalSettingOutcomesPerfectlyAnticorrelated)
        (by rfl) quantumPerfect
  have matchingMeasurementClaim :
      argument.ClaimHolds
        context.interpretAtom .matchingMeasurementAvailability :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .matchingMeasurementAvailability
        (.atom .sameComponentMeasurementAvailableForEveryChosenDirection)
        (by rfl) matchingMeasurements
  have localityClaim :
      argument.ClaimHolds context.interpretAtom .localityHypothesis :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .localityHypothesis
        (.atom .distantMagnetOrientationDoesNotAffectLocalResult)
        (by rfl) locality
  have predictableClaim :
      argument.ClaimHolds context.interpretAtom .perfectPredictability :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .perfectPredictability
        (.atom .anyChosenRemoteSpinResultPredictableInAdvance)
        (by rfl) predictable
  have predeterminationInferenceClaim :
      argument.ClaimHolds context.interpretAtom .predeterminationInference :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .predeterminationInference
        (.impl
          (Formula.conjunct
            [ .atom .equalSettingOutcomesPerfectlyAnticorrelated,
              .atom .distantMagnetOrientationDoesNotAffectLocalResult,
              .atom .anyChosenRemoteSpinResultPredictableInAdvance ])
          (.atom .allPossibleSpinComponentResultsPredetermined))
        (by rfl) (by
          rintro ⟨_, localityPremise, predictablePremise, _⟩
          exact eprPrinciple predictablePremise localityPremise)
  have predeterminedClaim :
      argument.ClaimHolds context.interpretAtom .predeterminedOutcomes :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .predeterminedOutcomes
        (.atom .allPossibleSpinComponentResultsPredetermined)
        (by rfl) predetermined
  have wavefunctionClaim :
      argument.ClaimHolds
        context.interpretAtom .wavefunctionIndividualLimitation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .wavefunctionIndividualLimitation
        (.atom .wavefunctionDoesNotDetermineIndividualResult)
        (by rfl) wavefunctionLimitation
  have moreCompleteClaim :
      argument.ClaimHolds context.interpretAtom .moreCompleteSpecification :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .moreCompleteSpecification
        (.atom .moreCompleteStateSpecificationPossible)
        (by rfl) moreComplete
  have hiddenParameterClaim :
      argument.ClaimHolds context.interpretAtom .hiddenParameterGenerality :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .hiddenParameterGenerality
        (.atom .hiddenParameterMayBeArbitraryCollection)
        (by rfl) hiddenParameterGeneral
  have dichotomicClaim :
      argument.ClaimHolds context.interpretAtom .binaryOutcomeFunctions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .binaryOutcomeFunctions
        (.atom .outcomeFunctionsTakeValuesPlusOrMinusOne)
        (by rfl) dichotomic
  have realizationClaim :
      argument.ClaimHolds
        context.interpretAtom .predeterminedResponseRealization :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .predeterminedResponseRealization
        (.atom .candidateModelRealizesEPRPredeterminedResponses)
        (by rfl) predeterminedResponseRealization
  have localDependenceClaim :
      argument.ClaimHolds context.interpretAtom .localOutcomeDependence :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .localOutcomeDependence
        (.atom .eachOutcomeDependsOnlyOnLocalSettingAndHiddenState)
        (by rfl) localFunctionalForm
  have normalizationClaim :
      argument.ClaimHolds context.interpretAtom .normalizedDistribution :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .normalizedDistribution
        (.atom .hiddenStateDistributionNormalized)
        (by rfl) normalization
  have localCorrelationClaim :
      argument.ClaimHolds context.interpretAtom .localCorrelationForm :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .localCorrelationForm
        (.atom .correlationHasLocalHiddenVariableFormEq2)
        (by rfl) localCorrelation
  have singletClaim :
      argument.ClaimHolds context.interpretAtom .singletQuantumCorrelation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singletQuantumCorrelation
        (.atom .singletCorrelationEqualsNegativeDotProductEq3)
        (by rfl) singletCorrelation
  have agreementClaim :
      argument.ClaimHolds
        context.interpretAtom .statisticalAgreementRequirement :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .statisticalAgreementRequirement
        (.atom .completionRetainsQuantumCorrelationPrediction)
        (by rfl) agreement
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        eprFormulationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specifyExperiment, .statePerfectAnticorrelation,
        .stateMatchingMeasurementAvailability,
        .stateLocalityHypothesis, .inferPerfectPredictability,
        .formulatePredeterminationInference, .inferPredeterminedOutcomes,
        .stateWavefunctionLimitation, .inferMoreCompleteSpecification,
        .generalizeHiddenParameter, .defineBinaryOutcomeFunctions,
        .statePredeterminedResponseRealization,
        .encodeLocalOutcomeDependence, .normalizeHiddenDistribution,
        .defineLocalCorrelation, .stateSingletQuantumCorrelation,
        .requireStatisticalAgreement]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specifyExperiment
          .experimentSetup stepIdsNodup (by decide) experimentClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePerfectAnticorrelation
          .perfectAnticorrelation stepIdsNodup (by decide) perfectClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateMatchingMeasurementAvailability
          [.experimentSetup] .matchingMeasurementAvailability
          stepIdsNodup (by decide)
      intro premises
      have experimentPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .experimentSetup
            (.atom .separatedSpinSingletExperiment)
            (by rfl) (premises .experimentSetup (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .matchingMeasurementAvailability
          (.atom .sameComponentMeasurementAvailableForEveryChosenDirection)
          (by rfl)
          (BellFramework.matching_measurements_available_in_experiment
            context.matchingMeasurementAvailable
              experimentProvidesMatchingMeasurements experimentPremise)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateLocalityHypothesis
          .localityHypothesis stepIdsNodup (by decide) localityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferPerfectPredictability
          [.perfectAnticorrelation, .matchingMeasurementAvailability]
          .perfectPredictability
          stepIdsNodup (by decide)
      intro premises
      have perfect :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .perfectAnticorrelation
            (.atom .equalSettingOutcomesPerfectlyAnticorrelated)
            (by rfl) (premises .perfectAnticorrelation (by simp))
      have matching :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .matchingMeasurementAvailability
            (.atom .sameComponentMeasurementAvailableForEveryChosenDirection)
            (by rfl)
            (premises .matchingMeasurementAvailability (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .perfectPredictability
          (.atom .anyChosenRemoteSpinResultPredictableInAdvance)
          (by rfl)
          (BellFramework.matching_measurement_and_anticorrelation_give_predictability
            context.framework context.remotePredictionReality
              context.matchingMeasurementAvailable predictabilityPrinciple
                perfect matching)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .formulatePredeterminationInference
          .predeterminationInference stepIdsNodup (by decide)
            predeterminationInferenceClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferPredeterminedOutcomes
          [.perfectAnticorrelation, .localityHypothesis,
            .perfectPredictability, .predeterminationInference]
          .predeterminedOutcomes stepIdsNodup (by decide)
      intro premises
      have perfect :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .perfectAnticorrelation
            (.atom .equalSettingOutcomesPerfectlyAnticorrelated)
            (by rfl) (premises .perfectAnticorrelation (by simp))
      have localityPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .localityHypothesis
            (.atom .distantMagnetOrientationDoesNotAffectLocalResult)
            (by rfl) (premises .localityHypothesis (by simp))
      have predicted :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .perfectPredictability
            (.atom .anyChosenRemoteSpinResultPredictableInAdvance)
            (by rfl) (premises .perfectPredictability (by simp))
      have inference :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .predeterminationInference
            (.impl
              (Formula.conjunct
                [ .atom .equalSettingOutcomesPerfectlyAnticorrelated,
                  .atom .distantMagnetOrientationDoesNotAffectLocalResult,
                  .atom .anyChosenRemoteSpinResultPredictableInAdvance ])
              (.atom .allPossibleSpinComponentResultsPredetermined))
            (by rfl) (premises .predeterminationInference (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .predeterminedOutcomes
          (.atom .allPossibleSpinComponentResultsPredetermined)
          (by rfl)
          (inference ⟨perfect, localityPremise, predicted, trivial⟩)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateWavefunctionLimitation
          .wavefunctionIndividualLimitation stepIdsNodup (by decide)
            wavefunctionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferMoreCompleteSpecification
          [.predeterminedOutcomes, .wavefunctionIndividualLimitation]
          .moreCompleteSpecification stepIdsNodup (by decide)
      intro premises
      have predeterminedFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .predeterminedOutcomes
            (.atom .allPossibleSpinComponentResultsPredetermined)
            (by rfl) (premises .predeterminedOutcomes (by simp))
      have wavefunctionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .wavefunctionIndividualLimitation
            (.atom .wavefunctionDoesNotDetermineIndividualResult)
            (by rfl)
            (premises .wavefunctionIndividualLimitation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .moreCompleteSpecification
          (.atom .moreCompleteStateSpecificationPossible)
          (by rfl)
          (completionPrinciple predeterminedFromPremises
            wavefunctionFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .generalizeHiddenParameter
          .hiddenParameterGenerality stepIdsNodup (by decide)
            hiddenParameterClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineBinaryOutcomeFunctions
          .binaryOutcomeFunctions stepIdsNodup (by decide)
            dichotomicClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePredeterminedResponseRealization
          .predeterminedResponseRealization stepIdsNodup (by decide)
            realizationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .encodeLocalOutcomeDependence
          [.predeterminedOutcomes, .localityHypothesis,
            .binaryOutcomeFunctions, .predeterminedResponseRealization]
          .localOutcomeDependence stepIdsNodup (by decide)
      intro premises
      have predeterminedPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .predeterminedOutcomes
            (.atom .allPossibleSpinComponentResultsPredetermined)
            (by rfl) (premises .predeterminedOutcomes (by simp))
      have localityPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .localityHypothesis
            (.atom .distantMagnetOrientationDoesNotAffectLocalResult)
            (by rfl) (premises .localityHypothesis (by simp))
      have binary :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .binaryOutcomeFunctions
            (.atom .outcomeFunctionsTakeValuesPlusOrMinusOne)
            (by rfl) (premises .binaryOutcomeFunctions (by simp))
      have realization :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .predeterminedResponseRealization
            (.atom .candidateModelRealizesEPRPredeterminedResponses)
            (by rfl)
            (premises .predeterminedResponseRealization (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .localOutcomeDependence
          (.atom .eachOutcomeDependsOnlyOnLocalSettingAndHiddenState)
          (by rfl) (realization predeterminedPremise localityPremise binary)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .normalizeHiddenDistribution
          .normalizedDistribution stepIdsNodup (by decide)
            normalizationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .defineLocalCorrelation
          [.binaryOutcomeFunctions, .localOutcomeDependence,
            .normalizedDistribution]
          .localCorrelationForm stepIdsNodup (by decide)
      intro premises
      have binary :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .binaryOutcomeFunctions
            (.atom .outcomeFunctionsTakeValuesPlusOrMinusOne)
            (by rfl) (premises .binaryOutcomeFunctions (by simp))
      have localDependencePremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .localOutcomeDependence
            (.atom .eachOutcomeDependsOnlyOnLocalSettingAndHiddenState)
            (by rfl) (premises .localOutcomeDependence (by simp))
      have normalized :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .normalizedDistribution
            (.atom .hiddenStateDistributionNormalized)
            (by rfl) (premises .normalizedDistribution (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .localCorrelationForm
          (.atom .correlationHasLocalHiddenVariableFormEq2)
          (by rfl)
          (correlationDefinition binary localDependencePremise normalized)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSingletQuantumCorrelation
          .singletQuantumCorrelation stepIdsNodup (by decide) singletClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .requireStatisticalAgreement
          [.moreCompleteSpecification] .statisticalAgreementRequirement
          stepIdsNodup (by decide)
      intro premises
      have completion :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .moreCompleteSpecification
            (.atom .moreCompleteStateSpecificationPossible)
            (by rfl) (premises .moreCompleteSpecification (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .statisticalAgreementRequirement
          (.atom .completionRetainsQuantumCorrelationPrediction)
          (by rfl) (agreementPrinciple completion)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .eprFormulation
      eprFormulationRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument eprFormulationRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/--
Bell's section-III single-spin construction is realized by its own source
route, rather than being compressed into an existential label.
-/
theorem single_particle_construction_route_is_semantically_realized
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (account :
      context.framework.singleParticleHiddenVariableAccount
        context.candidateModel)
    (geometry :
      BellFramework.SingleSpinIllustrationData.HasPolarizedPureSpinGeometry
        (context.framework.singleParticleIllustration context.candidateModel))
    (hemisphereLaw :
      BellFramework.SingleSpinIllustrationData.HasUniformPolarizedHemisphereLaw
        (context.framework.singleParticleIllustration context.candidateModel))
    (signRule :
      BellFramework.SingleSpinIllustrationData.ResponseUsesRotatedSignAwayFromBoundary
        (context.framework.singleParticleIllustration context.candidateModel))
    (boundary :
      BellFramework.SingleSpinIllustrationData.BoundaryHasZeroAverageWeight
        (context.framework.singleParticleIllustration context.candidateModel))
    (averagePrinciple :
      BellFramework.SingleSpinIllustrationData.UniformHemisphereSignAveragePrinciple
        (context.framework.singleParticleIllustration context.candidateModel))
    (calibration :
      BellFramework.SingleSpinIllustrationData.HasRotationCalibration
        (context.framework.singleParticleIllustration context.candidateModel)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singleParticleConstruction := by
  let data := context.framework.singleParticleIllustration context.candidateModel
  have averageLaw :
      BellFramework.SingleSpinIllustrationData.HasHemisphereSignAverage data :=
    averagePrinciple hemisphereLaw signRule boundary
  have expectation :
      BellFramework.SingleSpinIllustrationData.ReproducesPureSpinExpectation
        data :=
    BellFramework.single_spin_average_and_rotation_calibration_reproduce_quantum_expectation
      data averageLaw calibration
  have illustration :
      context.framework.HasSingleParticleHiddenVariableAccount :=
    ⟨context.candidateModel, account, geometry, hemisphereLaw, signRule,
      boundary, averageLaw, calibration, expectation⟩
  have geometryClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticlePureStateGeometry :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticlePureStateGeometry
        (.atom .singleParticlePureSpinGeometry)
        (by rfl) geometry
  have hemisphereClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticleHemisphereLaw :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticleHemisphereLaw
        (.atom .singleParticleUniformHemisphereLaw)
        (by rfl) hemisphereLaw
  have signClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticleSignResponse :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticleSignResponse
        (.atom .singleParticleRotatedSignResponseEq4)
        (by rfl) signRule
  have boundaryClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticleZeroBoundary :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticleZeroBoundary
        (.atom .singleParticleBoundaryHasZeroWeight)
        (by rfl) boundary
  have averageClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticleAverage :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticleAverage
        (.atom .singleParticleHemisphereAverageEq5)
        (by rfl) averageLaw
  have calibrationClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticleRotationCalibration :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticleRotationCalibration
        (.atom .singleParticleRotationCalibrationEq6)
        (by rfl) calibration
  have expectationClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticleExpectation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticleExpectation
        (.atom .singleParticleQuantumExpectationEq7)
        (by rfl) expectation
  have illustrationClaim :
      argument.ClaimHolds
        context.interpretAtom .singleParticleIllustration :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .singleParticleIllustration
        (.atom (.hiddenVariableAccountExists .singleSpinMeasurements))
        (by rfl) illustration
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        singleParticleConstructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSingleParticlePureStateGeometry,
        .stateSingleParticleHemisphereLaw,
        .defineSingleParticleSignResponse,
        .recordSingleParticleZeroBoundary,
        .calculateSingleParticleAverage,
        .calibrateSingleParticleRotation,
        .deriveSingleParticleExpectation,
        .constructSingleParticleModel]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSingleParticlePureStateGeometry
          .singleParticlePureStateGeometry stepIdsNodup (by decide)
            geometryClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSingleParticleHemisphereLaw
          .singleParticleHemisphereLaw stepIdsNodup (by decide)
            hemisphereClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineSingleParticleSignResponse
          .singleParticleSignResponse stepIdsNodup (by decide) signClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .recordSingleParticleZeroBoundary
          .singleParticleZeroBoundary stepIdsNodup (by decide) boundaryClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateSingleParticleAverage
          [.singleParticleHemisphereLaw, .singleParticleSignResponse,
            .singleParticleZeroBoundary]
          .singleParticleAverage stepIdsNodup (by decide)
      intro premises
      have hemispherePremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleHemisphereLaw
            (.atom .singleParticleUniformHemisphereLaw)
            (by rfl) (premises .singleParticleHemisphereLaw (by simp))
      have signPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleSignResponse
            (.atom .singleParticleRotatedSignResponseEq4)
            (by rfl) (premises .singleParticleSignResponse (by simp))
      have boundaryPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleZeroBoundary
            (.atom .singleParticleBoundaryHasZeroWeight)
            (by rfl) (premises .singleParticleZeroBoundary (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .singleParticleAverage
          (.atom .singleParticleHemisphereAverageEq5)
          (by rfl)
          (averagePrinciple hemispherePremise signPremise boundaryPremise)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .calibrateSingleParticleRotation
          .singleParticleRotationCalibration stepIdsNodup (by decide)
            calibrationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSingleParticleExpectation
          [.singleParticleAverage, .singleParticleRotationCalibration]
          .singleParticleExpectation stepIdsNodup (by decide)
      intro premises
      have averagePremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleAverage
            (.atom .singleParticleHemisphereAverageEq5)
            (by rfl) (premises .singleParticleAverage (by simp))
      have calibrationPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleRotationCalibration
            (.atom .singleParticleRotationCalibrationEq6)
            (by rfl)
            (premises .singleParticleRotationCalibration (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .singleParticleExpectation
          (.atom .singleParticleQuantumExpectationEq7)
          (by rfl)
          (BellFramework.single_spin_average_and_rotation_calibration_reproduce_quantum_expectation
            data averagePremise calibrationPremise)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructSingleParticleModel
          [.singleParticlePureStateGeometry, .singleParticleHemisphereLaw,
            .singleParticleSignResponse, .singleParticleZeroBoundary,
            .singleParticleAverage, .singleParticleRotationCalibration,
            .singleParticleExpectation]
          .singleParticleIllustration stepIdsNodup (by decide)
      intro premises
      have geometryPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticlePureStateGeometry
            (.atom .singleParticlePureSpinGeometry)
            (by rfl)
            (premises .singleParticlePureStateGeometry (by simp))
      have hemispherePremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleHemisphereLaw
            (.atom .singleParticleUniformHemisphereLaw)
            (by rfl) (premises .singleParticleHemisphereLaw (by simp))
      have signPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleSignResponse
            (.atom .singleParticleRotatedSignResponseEq4)
            (by rfl) (premises .singleParticleSignResponse (by simp))
      have boundaryPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleZeroBoundary
            (.atom .singleParticleBoundaryHasZeroWeight)
            (by rfl) (premises .singleParticleZeroBoundary (by simp))
      have averagePremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleAverage
            (.atom .singleParticleHemisphereAverageEq5)
            (by rfl) (premises .singleParticleAverage (by simp))
      have calibrationPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleRotationCalibration
            (.atom .singleParticleRotationCalibrationEq6)
            (by rfl)
            (premises .singleParticleRotationCalibration (by simp))
      have expectationPremise :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleExpectation
            (.atom .singleParticleQuantumExpectationEq7)
            (by rfl) (premises .singleParticleExpectation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .singleParticleIllustration
          (.atom (.hiddenVariableAccountExists .singleSpinMeasurements))
          (by rfl)
          ⟨context.candidateModel, account, geometryPremise,
            hemispherePremise, signPremise, boundaryPremise, averagePremise,
            calibrationPremise, expectationPremise⟩
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .singleParticleConstruction
      singleParticleConstructionRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument singleParticleConstructionRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/-- Bell's three examples formally delimit the scope of the no-go theorem. -/
theorem scope_illustrations_route_is_semantically_realized
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (localCorrelation :
      context.framework.HasLocalCorrelationForm context.candidateModel)
    (singletFormula : context.framework.QuantumSingletCorrelationFormula)
    (exactRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactContradiction)
    (singleParticleRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singleParticleConstruction)
    (restrictedCalculation :
      context.framework.RestrictedCorrelationIllustrationCalculation
        context.candidateModel)
    (nonlocalCalculation :
      context.framework.NonlocalCorrelationIllustrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeIllustrations := by
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        scopeIllustrationsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.constructRestrictedCorrelationModel,
        .calculateIsotropicProductMixture,
        .constructNonlocalCorrelationModel, .delimitHiddenVariableNoGo,
        .identifyLocalityAsEssential]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructRestrictedCorrelationModel
          [.localCorrelationForm] .restrictedCorrelationIllustration
          stepIdsNodup (by decide)
      intro premises
      have localForm :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .localCorrelationForm
            (.atom .correlationHasLocalHiddenVariableFormEq2)
            (by rfl) (premises .localCorrelationForm (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .restrictedCorrelationIllustration
          (.atom (.hiddenVariableAccountExists
            .selectedBipartiteCorrelations))
          (by rfl) (restrictedCalculation localForm)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateIsotropicProductMixture
          [] .isotropicProductMixtureComparison stepIdsNodup (by decide)
      intro _premises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .isotropicProductMixtureComparison
          (.atom .isotropicProductMixtureCorrelationEq11)
          (by rfl) FiniteSpinPair.source_equation_eleven_is_realized
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructNonlocalCorrelationModel
          [.singletQuantumCorrelation] .nonlocalCorrelationIllustration
          stepIdsNodup (by decide)
      intro premises
      have formula :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singletQuantumCorrelation
            (.atom .singletCorrelationEqualsNegativeDotProductEq3)
            (by rfl) (premises .singletQuantumCorrelation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nonlocalCorrelationIllustration
          (.atom (.hiddenVariableAccountExists
            .fullSingletCorrelationWithDistantSettingDependence))
          (by rfl) (nonlocalCalculation formula)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .delimitHiddenVariableNoGo
          [.singleParticleIllustration, .restrictedCorrelationIllustration,
            .nonlocalCorrelationIllustration]
          .hiddenVariablesNotExcluded stepIdsNodup (by decide)
      intro premises
      have single :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singleParticleIllustration
            (.atom (.hiddenVariableAccountExists .singleSpinMeasurements))
            (by rfl) (premises .singleParticleIllustration (by simp))
      have restricted :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .restrictedCorrelationIllustration
            (.atom (.hiddenVariableAccountExists
              .selectedBipartiteCorrelations))
            (by rfl)
            (premises .restrictedCorrelationIllustration (by simp))
      have nonlocalAccount :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonlocalCorrelationIllustration
            (.atom (.hiddenVariableAccountExists
              .fullSingletCorrelationWithDistantSettingDependence))
            (by rfl)
            (premises .nonlocalCorrelationIllustration (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .hiddenVariablesNotExcluded
          (.atom .hiddenVariablesAloneAreNotExcluded)
          (by rfl)
          (BellFramework.scope_illustrations_preserve_hidden_variable_possibility
            context.framework ⟨single, restricted, nonlocalAccount⟩)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyLocalityAsEssential
          [.nonlocalCorrelationIllustration,
            .hiddenVariablesNotExcluded, .exactIncompatibility]
          .localityEssential stepIdsNodup (by decide)
      intro premises
      have nonlocalAccount :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonlocalCorrelationIllustration
            (.atom (.hiddenVariableAccountExists
              .fullSingletCorrelationWithDistantSettingDependence))
            (by rfl)
            (premises .nonlocalCorrelationIllustration (by simp))
      have _hiddenVariablesRemain :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .hiddenVariablesNotExcluded
            (.atom .hiddenVariablesAloneAreNotExcluded)
            (by rfl) (premises .hiddenVariablesNotExcluded (by simp))
      have noRepresentation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .exactIncompatibility
            (.neg (.atom .exactLocalHiddenVariableRepresentationExists))
            (by rfl) (premises .exactIncompatibility (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .localityEssential
          (.atom .localityIsEssentialDifficulty)
          (by rfl)
          ⟨nonlocalAccount, noRepresentation⟩
  have single :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .singleParticleConstruction
        .singleParticleIllustration
        (.atom (.hiddenVariableAccountExists .singleSpinMeasurements))
        singleParticleRoute
        (by change ClaimId.singleParticleIllustration ∈ singleParticleConstructionRoute.outputs; decide)
        (by rfl)
  have noRepresentation :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .exactContradiction .exactIncompatibility
        (.neg (.atom .exactLocalHiddenVariableRepresentationExists))
        exactRoute
        (by change ClaimId.exactIncompatibility ∈ exactContradictionRoute.outputs; decide)
        (by rfl)
  have restricted := restrictedCalculation localCorrelation
  have nonlocalAccount := nonlocalCalculation singletFormula
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom
      [.restrictedCorrelationIllustration,
        .isotropicProductMixtureComparison, .nonlocalCorrelationIllustration,
        .hiddenVariablesNotExcluded, .localityEssential]
    intro claimId membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .restrictedCorrelationIllustration
          (.atom (.hiddenVariableAccountExists .selectedBipartiteCorrelations))
          (by rfl) restricted
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .isotropicProductMixtureComparison
          (.atom .isotropicProductMixtureCorrelationEq11) (by rfl)
          FiniteSpinPair.source_equation_eleven_is_realized
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nonlocalCorrelationIllustration
          (.atom (.hiddenVariableAccountExists .fullSingletCorrelationWithDistantSettingDependence))
          (by rfl) nonlocalAccount
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .hiddenVariablesNotExcluded
          (.atom .hiddenVariablesAloneAreNotExcluded) (by rfl)
          (BellFramework.scope_illustrations_preserve_hidden_variable_possibility
            context.framework ⟨single, restricted, nonlocalAccount⟩)
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .localityEssential
          (.atom .localityIsEssentialDifficulty) (by rfl)
          ⟨nonlocalAccount, noRepresentation⟩

/--
Bell's exact-contradiction source route is realized by the primary eqs.
(13)-(15) theorem chain and the quantum violation. The inequality is scoped
to a normalized reproducing local candidate. The global no-go quantifies
over proposed representations; it does not consume an actual EPR candidate.
-/
theorem exact_contradiction_route_is_semantically_realized
    [Ring Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (singletFormula : context.framework.QuantumSingletCorrelationFormula)
    (orderIsStandard :
      context.framework.order = orderedRingCorrelationOrder Value)
    (sameSettingSpecialization :
      context.framework.SingletFormulaGivesPerfectAnticorrelation)
    (opposition :
      context.framework.PerfectAnticorrelationForcesOppositeResponses)
    (rewrite :
      context.framework.OppositeResponsesGiveSingleResponseForm)
    (averageRepresentation :
      context.framework.SingleResponseFormHasAverageRepresentation)
    (violationCalculation :
      context.framework.QuantumSingletViolationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactContradiction := by
  have quantumPerfect := sameSettingSpecialization singletFormula
  have noRepresentation :=
    BellFramework.no_exact_local_representation_from_original_derivation
      context.framework orderIsStandard quantumPerfect
        opposition rewrite averageRepresentation singletFormula
          violationCalculation
  have conditionalBound :
      (context.framework.hiddenStateDistributionIsNormalized context.candidateModel ∧
        context.framework.HasLocalCorrelationForm context.candidateModel ∧
        context.framework.ReproducesQuantumCorrelation context.candidateModel ∧ True) →
      BellFramework.SatisfiesBell1964Inequality context.framework.order
        (context.framework.modelCorrelation context.candidateModel) := by
    rintro ⟨normalized, localForm, agreement, _⟩
    exact BellFramework.reproducing_local_model_satisfies_bell_inequality
      context.framework context.candidateModel ⟨normalized, localForm⟩ agreement
        quantumPerfect opposition rewrite
          (BellFramework.represented_single_response_form_satisfies_bell_inequality
            context.framework orderIsStandard averageRepresentation)
  have hiddenAverageClaim :
      argument.ClaimHolds context.interpretAtom .hiddenAverageLaws :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .hiddenAverageLaws
        (.atom .singleResponseAverageObeysNormalizedPositiveLinearity)
        (by rfl) averageRepresentation
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        exactContradictionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specializeSameSettingCorrelation, .inferOutcomeOpposition,
        .rewriteCorrelation, .stateHiddenAverageLaws,
        .deriveBellInequality,
        .evaluateQuantumViolation, .concludeExactIncompatibility]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .specializeSameSettingCorrelation
          [.singletQuantumCorrelation] .sameSettingQuantumMinimum
          stepIdsNodup (by decide)
      intro premises
      have formula :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singletQuantumCorrelation
            (.atom .singletCorrelationEqualsNegativeDotProductEq3)
            (by rfl) (premises .singletQuantumCorrelation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .sameSettingQuantumMinimum
          (.atom .sameSettingSingletCorrelationEqualsMinusOne)
          (by rfl) (sameSettingSpecialization formula)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferOutcomeOpposition
          [.binaryOutcomeFunctions, .normalizedDistribution,
            .localCorrelationForm, .sameSettingQuantumMinimum,
            .statisticalAgreementRequirement]
          .outcomeOpposition stepIdsNodup (by decide)
      intro premises
      have normalized :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .normalizedDistribution
            (.atom .hiddenStateDistributionNormalized)
            (by rfl) (premises .normalizedDistribution (by simp))
      have correlation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .localCorrelationForm
            (.atom .correlationHasLocalHiddenVariableFormEq2)
            (by rfl) (premises .localCorrelationForm (by simp))
      have perfect :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .sameSettingQuantumMinimum
            (.atom .sameSettingSingletCorrelationEqualsMinusOne)
            (by rfl) (premises .sameSettingQuantumMinimum (by simp))
      have reproduces :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .statisticalAgreementRequirement
            (.atom .completionRetainsQuantumCorrelationPrediction)
            (by rfl)
            (premises .statisticalAgreementRequirement (by simp))
      have localModelFromPremises :
          context.framework.IsLocalHiddenVariableModel
            context.candidateModel :=
        ⟨normalized, correlation⟩
      obtain
        ⟨localResponsesFromPremises, factorizesFromPremises,
          localAverageFromPremises⟩ := correlation
      have modelPerfectFromPremises :=
        context.framework.agreement_transfers_perfect_anticorrelation
          context.candidateModel reproduces perfect
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .outcomeOpposition
          (.atom .oppositeOutcomesAlmostEverywhereEq13)
          (by rfl)
          ⟨localResponsesFromPremises, factorizesFromPremises,
            localAverageFromPremises,
            opposition context.candidateModel localResponsesFromPremises
              localModelFromPremises.1 factorizesFromPremises
              localAverageFromPremises modelPerfectFromPremises⟩
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .rewriteCorrelation
          [.localCorrelationForm, .outcomeOpposition]
          .correlationRewrite stepIdsNodup (by decide)
      intro premises
      have _correlation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .localCorrelationForm
            (.atom .correlationHasLocalHiddenVariableFormEq2)
            (by rfl) (premises .localCorrelationForm (by simp))
      have oppositeFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .outcomeOpposition
            (.atom .oppositeOutcomesAlmostEverywhereEq13)
            (by rfl) (premises .outcomeOpposition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .correlationRewrite
          (.atom .correlationRewrittenUsingOneOutcomeFunctionEq14)
          (by rfl)
          (by
            obtain
              ⟨localResponsesFromPremises, factorizesFromPremises,
                localAverageFromPremises, oppositeResponsesFromPremises⟩ :=
              oppositeFromPremises
            exact
              ⟨localResponsesFromPremises, factorizesFromPremises,
                rewrite context.candidateModel localResponsesFromPremises
                  localAverageFromPremises
                  oppositeResponsesFromPremises⟩)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateHiddenAverageLaws
          .hiddenAverageLaws stepIdsNodup (by decide)
            hiddenAverageClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBellInequality
          [.binaryOutcomeFunctions, .normalizedDistribution,
            .correlationRewrite, .hiddenAverageLaws]
          .bellInequality stepIdsNodup (by decide)
      intro premises
      have averageRepresentationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .hiddenAverageLaws
            (.atom .singleResponseAverageObeysNormalizedPositiveLinearity)
            (by rfl) (premises .hiddenAverageLaws (by simp))
      have singleFormFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .correlationRewrite
            (.atom .correlationRewrittenUsingOneOutcomeFunctionEq14)
            (by rfl) (premises .correlationRewrite (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .bellInequality
          (.impl
            (Formula.conjunct
              [.atom .hiddenStateDistributionNormalized,
                .atom .correlationHasLocalHiddenVariableFormEq2,
                .atom .completionRetainsQuantumCorrelationPrediction])
            (.atom .bellInequalityEq15))
          (by rfl)
          (by
            intro _candidate
            obtain
              ⟨localResponsesFromPremises, _,
                singleResponseFormFromPremises⟩ :=
              singleFormFromPremises
            have deriveFromPremises :=
              BellFramework.represented_single_response_form_satisfies_bell_inequality
                context.framework orderIsStandard
                  averageRepresentationFromPremises
            exact
              deriveFromPremises localResponsesFromPremises
                (context.framework.modelCorrelation context.candidateModel)
                singleResponseFormFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .evaluateQuantumViolation
          [.singletQuantumCorrelation, .bellInequality]
          .quantumViolation stepIdsNodup (by decide)
      intro premises
      have formula :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singletQuantumCorrelation
            (.atom .singletCorrelationEqualsNegativeDotProductEq3)
            (by rfl) (premises .singletQuantumCorrelation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .quantumViolation
          (.atom .singletCorrelationViolatesBellInequality)
          (by rfl) (violationCalculation formula)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .concludeExactIncompatibility
          [.localCorrelationForm, .statisticalAgreementRequirement,
            .bellInequality, .quantumViolation]
          .exactIncompatibility stepIdsNodup (by decide)
      intro _premises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .exactIncompatibility
          (.neg (.atom .exactLocalHiddenVariableRepresentationExists))
          (by rfl) noRepresentation
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom
      [.bellInequality, .quantumViolation, .exactIncompatibility]
    intro claimId membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .bellInequality
          (.impl
            (Formula.conjunct
              [.atom .hiddenStateDistributionNormalized,
                .atom .correlationHasLocalHiddenVariableFormEq2,
                .atom .completionRetainsQuantumCorrelationPrediction])
            (.atom .bellInequalityEq15)) (by rfl) conditionalBound
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .quantumViolation
          (.atom .singletCorrelationViolatesBellInequality) (by rfl)
          (violationCalculation singletFormula)
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .exactIncompatibility
          (.neg (.atom .exactLocalHiddenVariableRepresentationExists)) (by rfl)
          noRepresentation

/-- Bell's averaged-setting route is realized by its positive error gap. -/
theorem robust_nonapproximability_route_is_semantically_realized
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (normalized :
      context.framework.hiddenStateDistributionIsNormalized context.candidateModel)
    (localCorrelation :
      context.framework.HasLocalCorrelationForm context.candidateModel)
    (singletFormula : context.framework.QuantumSingletCorrelationFormula)
    (averaging :
      context.framework.AveragedCorrelationConstructionPrinciple
        context.candidateModel context.averagedSettingAnalysis)
    (selectApproximation :
      context.framework.HasArbitrarilyAccurateLocalApproximation →
        context.framework.SelectedUniformLocalApproximationAt
          context.candidateModel context.averagedSettingAnalysis)
    (estimateCalculation :
      context.framework.AveragedApproximationEstimateCalculation
        context.candidateModel context.averagedSettingAnalysis)
    (gapCalculation :
      context.framework.ApproximationGapCalculation
        context.candidateModel context.averagedSettingAnalysis) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .robustNonapproximability := by
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  constructor
  · change argument.StepsSound context.interpretAtom
      [.introduceAveragedCorrelations, .supposeUniformApproximation,
        .deriveAveragedEstimate, .deriveApproximationLowerBound,
        .concludeNonapproximability]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .introduceAveragedCorrelations
          [.localCorrelationForm, .singletQuantumCorrelation]
          .averagedCorrelationSetup stepIdsNodup (by decide)
      intro premises
      have correlation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .localCorrelationForm
            (.atom .correlationHasLocalHiddenVariableFormEq2)
            (by rfl) (premises .localCorrelationForm (by simp))
      have formula :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singletQuantumCorrelation
            (.atom .singletCorrelationEqualsNegativeDotProductEq3)
            (by rfl) (premises .singletQuantumCorrelation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .averagedCorrelationSetup
          (.atom .averagedSettingCorrelationsIntroduced)
          (by rfl) (averaging correlation formula)
    · exact PaperArgument.stepSound_of_reductio_hypothesis_lookup
        argument context.interpretAtom .supposeUniformApproximation
          stepIdsNodup (by decide)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAveragedEstimate
          [.binaryOutcomeFunctions, .normalizedDistribution,
            .averagedCorrelationSetup, .uniformApproximationHypothesis]
          .averagedApproximationEstimate stepIdsNodup (by decide)
      intro premises
      have binary :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .binaryOutcomeFunctions
            (.atom .outcomeFunctionsTakeValuesPlusOrMinusOne)
            (by rfl) (premises .binaryOutcomeFunctions (by simp))
      have normalized :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .normalizedDistribution
            (.atom .hiddenStateDistributionNormalized)
            (by rfl) (premises .normalizedDistribution (by simp))
      have setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .averagedCorrelationSetup
            (.atom .averagedSettingCorrelationsIntroduced)
            (by rfl) (premises .averagedCorrelationSetup (by simp))
      have arbitraryAccuracy :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .uniformApproximationHypothesis
            (.atom .uniformlyAccurateLocalApproximationExists)
            (by rfl)
            (premises .uniformApproximationHypothesis (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .averagedApproximationEstimate
          (.atom .averagedApproximationEstimateEqs18To21)
          (by rfl)
          (estimateCalculation binary normalized setup
            (selectApproximation arbitraryAccuracy))
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveApproximationLowerBound
          [.singletQuantumCorrelation, .averagedApproximationEstimate]
          .approximationLowerBound stepIdsNodup (by decide)
      intro premises
      have formula :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .singletQuantumCorrelation
            (.atom .singletCorrelationEqualsNegativeDotProductEq3)
            (by rfl) (premises .singletQuantumCorrelation (by simp))
      have estimate :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .averagedApproximationEstimate
            (.atom .averagedApproximationEstimateEqs18To21)
            (by rfl) (premises .averagedApproximationEstimate (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .approximationLowerBound
          (.atom .approximationErrorLowerBoundEq22)
          (by rfl) (gapCalculation formula estimate)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .concludeNonapproximability
          [.uniformApproximationHypothesis, .approximationLowerBound]
          .arbitraryCloseApproximationImpossible stepIdsNodup (by decide)
      intro premises
      have selectedGap :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .approximationLowerBound
            (.atom .approximationErrorLowerBoundEq22)
            (by rfl) (premises .approximationLowerBound (by simp))
      have gap :=
        BellFramework.selected_approximation_gap_supplies_bell_gap
          context.framework context.averagedSettingAnalysis selectedGap
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom
          .arbitraryCloseApproximationImpossible
          (.neg (.atom .arbitrarilyCloseLocalApproximationExists))
          (by rfl)
          (BellFramework.no_arbitrarily_accurate_local_approximation
            context.framework gap)
  · change argument.ClaimsHold context.interpretAtom
      [.arbitraryCloseApproximationImpossible]
    have dichotomic :=
      BellFramework.model_responses_are_dichotomic
        context.framework context.candidateModel
    have averagedSetup := averaging localCorrelation singletFormula
    have noArbitraryApproximation :
        ¬context.framework.HasArbitrarilyAccurateLocalApproximation := by
      intro arbitraryAccuracy
      have selectedApproximation := selectApproximation arbitraryAccuracy
      have averagedEstimate :=
        estimateCalculation dichotomic normalized averagedSetup
          selectedApproximation
      have selectedGap := gapCalculation singletFormula averagedEstimate
      have gap :=
        BellFramework.selected_approximation_gap_supplies_bell_gap
          context.framework context.averagedSettingAnalysis selectedGap
      exact
        (BellFramework.no_arbitrarily_accurate_local_approximation
          context.framework gap) arbitraryAccuracy
    intro claimId claimInOutputs
    simp at claimInOutputs
    rcases claimInOutputs with rfl
    exact PaperArgument.claimHolds_of_formula
      argument context.interpretAtom
        .arbitraryCloseApproximationImpossible
        (.neg (.atom .arbitrarilyCloseLocalApproximationExists))
        (by rfl) noArbitraryApproximation

/-- Bell's higher-dimensional reduction is realized conditionally. -/
theorem higher_dimensional_route_is_semantically_realized
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (observability :
      context.higherScenario.CompleteHermitianOperatorsAreObservable)
    (exactRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactContradiction)
    (subscenarioPrinciple :
      context.higherScenario.ObservabilitySupportsBellSubscenario)
    (reduction :
      context.higherScenario.BellSubscenarioTransportsNoGo
        (¬context.framework.HasExactLocalRepresentation)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherDimensionalGeneralization := by
  have observabilityClaim :
      argument.ClaimHolds context.interpretAtom .observabilityAssumption :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .observabilityAssumption
        (.atom .everyCompleteHermitianOperatorIsObservable)
        (by rfl) observability
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        higherDimensionalGeneralizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservabilityAssumption, .reduceToTwoDimensionalSubspaces,
        .generalizeIncompatibility]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateObservabilityAssumption
          .observabilityAssumption stepIdsNodup (by decide)
            observabilityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .reduceToTwoDimensionalSubspaces
          [.observabilityAssumption] .twoDimensionalSubspaceReduction
          stepIdsNodup (by decide)
      intro premises
      have observable :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .observabilityAssumption
            (.atom .everyCompleteHermitianOperatorIsObservable)
            (by rfl) (premises .observabilityAssumption (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .twoDimensionalSubspaceReduction
          (.atom
            .higherDimensionalSystemsContainAnalogousTwoDimensionalSubspaces)
          (by rfl) (subscenarioPrinciple observable)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .generalizeIncompatibility
          [.exactIncompatibility, .twoDimensionalSubspaceReduction]
          .higherDimensionalIncompatibility stepIdsNodup (by decide)
      intro premises
      have noRepresentation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .exactIncompatibility
            (.neg (.atom .exactLocalHiddenVariableRepresentationExists))
            (by rfl) (premises .exactIncompatibility (by simp))
      have bellSubscenario :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .twoDimensionalSubspaceReduction
            (.atom
              .higherDimensionalSystemsContainAnalogousTwoDimensionalSubspaces)
            (by rfl)
            (premises .twoDimensionalSubspaceReduction (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .higherDimensionalIncompatibility
          (.neg
            (.atom .separablePredeterminationCompatibleWithAllQuantumStates))
          (by rfl) (reduction noRepresentation bellSubscenario)
  have noRepresentation :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .exactContradiction .exactIncompatibility
        (.neg (.atom .exactLocalHiddenVariableRepresentationExists))
        exactRoute
        (by change ClaimId.exactIncompatibility ∈ exactContradictionRoute.outputs; decide)
        (by rfl)
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom [.higherDimensionalIncompatibility]
    intro claimId membership
    simp only [List.mem_singleton] at membership
    subst claimId
    exact PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .higherDimensionalIncompatibility
        (.neg (.atom .separablePredeterminationCompatibleWithAllQuantumStates))
        (by rfl) (reduction noRepresentation (subscenarioPrinciple observability))

/--
Bell's final physical route is conditional on the no-go result and the
paper's explicit physical bridge principles.  It ends at conditional Lorentz
failure; Bell's limited-validity alternative is certified separately below.
-/
theorem physical_conclusion_route_is_semantically_realized
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (exactRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactContradiction)
    (experiment : context.separatedSingletExperiment)
    (bipartiteCorrelationDefinition :
      context.framework.BipartiteCorrelationDefinitionPrinciple
        context.candidateModel)
    (averageConversion :
      context.framework.FactorizedBipartiteAverageGivesLocalCorrelation)
    (separatedInfluenceIsInstantaneous :
      context.framework.SeparatedInfluenceIsInstantaneous
        context.separatedSingletExperiment)
    (lorentzCausalDirection :
      context.framework.LorentzInvariantInfluencePreservesCausalDirection) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalConclusion := by
  have noRepresentation :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .exactContradiction
        .exactIncompatibility
        (.neg (.atom .exactLocalHiddenVariableRepresentationExists))
        exactRoute
        (by change ClaimId.exactIncompatibility ∈ exactContradictionRoute.outputs; decide)
        (by rfl)
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        physicalConclusionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDeterministicSupplementCondition, .inferRemoteInfluence,
        .inferInstantaneousInfluence, .stateLorentzCausalDirectionCriterion,
        .inferLorentzIncompatibility]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateDeterministicSupplementCondition
          [.predeterminedOutcomes, .binaryOutcomeFunctions,
            .normalizedDistribution, .statisticalAgreementRequirement]
          .deterministicSupplementCondition stepIdsNodup (by decide)
      intro _premises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .deterministicSupplementCondition
          (.impl
            (Formula.conjunct
              [.atom .outcomeFunctionsTakeValuesPlusOrMinusOne,
                .atom .hiddenStateDistributionNormalized,
                .atom .completionRetainsQuantumCorrelationPrediction])
            (.atom .deterministicSupplementReproducesQuantumCorrelations))
          (by rfl)
          (by
            rintro ⟨binary, normalized, reproduces, _⟩
            exact ⟨normalized,
              bipartiteCorrelationDefinition binary normalized, reproduces⟩)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferRemoteInfluence
          [.exactIncompatibility, .deterministicSupplementCondition]
          .remoteInfluenceRequired stepIdsNodup (by decide)
      intro premises
      have noLocalRepresentation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .exactIncompatibility
            (.neg (.atom .exactLocalHiddenVariableRepresentationExists))
            (by rfl) (premises .exactIncompatibility (by simp))
      have supplementRule :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .deterministicSupplementCondition
            (.impl
              (Formula.conjunct
                [.atom .outcomeFunctionsTakeValuesPlusOrMinusOne,
                  .atom .hiddenStateDistributionNormalized,
                  .atom .completionRetainsQuantumCorrelationPrediction])
              (.atom .deterministicSupplementReproducesQuantumCorrelations))
            (by rfl) (premises .deterministicSupplementCondition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .remoteInfluenceRequired
          (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
            (.atom .distantSettingCanInfluenceRemoteReading))
          (by rfl)
          (by
            intro supplement
            exact BellFramework.reproducing_completion_requires_distant_influence
              context.framework noLocalRepresentation averageConversion
                context.candidateModel
                (supplementRule
                  ⟨context.framework.model_responses_are_dichotomic context.candidateModel,
                    supplement.1, supplement.2.2, True.intro⟩))
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferInstantaneousInfluence
          [.remoteInfluenceRequired, .experimentSetup]
          .instantaneousInfluence stepIdsNodup (by decide)
      intro premises
      have influence :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .remoteInfluenceRequired
            (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
              (.atom .distantSettingCanInfluenceRemoteReading))
            (by rfl) (premises .remoteInfluenceRequired (by simp))
      have separatedExperiment :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .experimentSetup
            (.atom .separatedSpinSingletExperiment)
            (by rfl) (premises .experimentSetup (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .instantaneousInfluence
          (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
            (.atom .influenceMustPropagateInstantaneously))
          (by rfl)
          (fun supplement => separatedInfluenceIsInstantaneous
            context.candidateModel separatedExperiment (influence supplement))
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateLorentzCausalDirectionCriterion
          [] .lorentzCausalDirectionCriterion stepIdsNodup (by decide)
      intro _premises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .lorentzCausalDirectionCriterion
          (.atom .lorentzInvariantInfluencePreservesCausalDirection)
          (by rfl) lorentzCausalDirection
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferLorentzIncompatibility
          [.remoteInfluenceRequired, .instantaneousInfluence,
            .lorentzCausalDirectionCriterion]
          .lorentzIncompatibility stepIdsNodup (by decide)
      intro premises
      have influence :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .remoteInfluenceRequired
            (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
              (.atom .distantSettingCanInfluenceRemoteReading))
            (by rfl) (premises .remoteInfluenceRequired (by simp))
      have instantaneous :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .instantaneousInfluence
            (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
              (.atom .influenceMustPropagateInstantaneously))
            (by rfl) (premises .instantaneousInfluence (by simp))
      have causalDirection :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .lorentzCausalDirectionCriterion
            (.atom .lorentzInvariantInfluencePreservesCausalDirection)
            (by rfl) (premises .lorentzCausalDirectionCriterion (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .lorentzIncompatibility
          (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
            (.neg (.atom .supplementedTheoryIsLorentzInvariant)))
          (by rfl)
          (by
            intro supplement lorentzInvariant
            exact
              (BellFramework.instantaneous_influence_reverses_causal_order_in_some_inertial_frame
                context.framework context.candidateModel (instantaneous supplement))
              (causalDirection context.candidateModel lorentzInvariant
                (influence supplement)))
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom
      [.remoteInfluenceRequired, .lorentzIncompatibility]
    intro claimId membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .remoteInfluenceRequired
          (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
            (.atom .distantSettingCanInfluenceRemoteReading))
          (by rfl)
          (BellFramework.reproducing_completion_requires_distant_influence
            context.framework noRepresentation averageConversion context.candidateModel)
    · exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .lorentzIncompatibility
          (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
            (.neg (.atom .supplementedTheoryIsLorentzInvariant)))
          (by rfl)
          (BellFramework.reproducing_completion_is_not_lorentz_invariant
            context.framework noRepresentation averageConversion
              context.separatedSingletExperiment experiment
              separatedInfluenceIsInstantaneous lorentzCausalDirection
              context.candidateModel)

/--
Bell's final caveat is an independent epistemic route: the paper treats
limited validity as conceivable, then proposes a fast-setting test of that
alternative.  The route does not consume the Lorentz-failure certificate.
-/
theorem limited_validity_alternative_route_is_semantically_realized
    (context :
      SemanticContext Setting HiddenState Model Value Error
        HigherState HigherObservable)
    (tentativeAlternative :
      context.tentativeLimitedValidityAlternative)
    (fastSettingExperiment :
      BellFramework.TentativeLimitedValidityMotivatesFastSettingExperiment
        context.experimentSituation.limitedValidityPossibility
        context.experimentSituation.limitedValidityEstablishment
        context.experimentSituation.selectedExperiment
        context.fastSettingExperimentSupportsQuantumPredictions
        context.quantumPredictionsRemainValidDuringParticleFlight) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .limitedValidityAlternative := by
  have caveatClaim :
      argument.ClaimHolds context.interpretAtom .limitedValidityCaveat :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .limitedValidityCaveat
        (.atom .quantumPredictionsMayHaveLimitedValidity)
        (by rfl) tentativeAlternative
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        limitedValidityAlternativeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.recordLimitedValidityCaveat, .identifyFastSettingExperiment]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .recordLimitedValidityCaveat
          .limitedValidityCaveat stepIdsNodup (by decide)
            caveatClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyFastSettingExperiment
          [.limitedValidityCaveat] .fastSettingExperiment
          stepIdsNodup (by decide)
      intro premises
      have caveat :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .limitedValidityCaveat
            (.atom .quantumPredictionsMayHaveLimitedValidity)
            (by rfl) (premises .limitedValidityCaveat (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .fastSettingExperiment
          (.atom .fastSettingChangeExperimentIsCrucial)
          (by rfl) (fastSettingExperiment caveat)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .limitedValidityAlternative
      limitedValidityAlternativeRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument limitedValidityAlternativeRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/-- The EPR route stays under its locality hypothesis; later outputs do not
require an actual reproducing local candidate from that hypothesis. -/
theorem route_semantic_realization_is_exhaustive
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
    ∀ routeId,
      if routeId = .eprFormulation then
        context.operationalLocality →
          routedArgument.RouteSemanticallyCertified context.interpretAtom routeId
      else routedArgument.RouteSemanticallyCertified context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

/-!
## Concrete Common-Law Source Routes

Only the exact correlation semantics are replaced here. All experiment,
completion, angular-averaging and spacetime data remain in the original
context. No EPR candidate is asserted to exist after the exact exclusion.
-/

noncomputable def withCommonProbabilityLaw [MeasurableSpace HiddenState]
    (context : SemanticContext CommonProbabilityLaw.UnitSetting HiddenState Model Real Error
      HigherState HigherObservable)
    (distribution : MeasureTheory.Measure HiddenState) :
    SemanticContext CommonProbabilityLaw.UnitSetting HiddenState Model Real Error
      HigherState HigherObservable :=
  { context with framework := context.framework.withCommonProbabilityLaw distribution }

/-- The source's exact route follows from the explicit integral interpretation and normalization.
Equation (13), equation (14), the restricted averaging laws and the quantum violation
are derived, not theorem inputs. No reproducing local-model certificate is assumed. -/
theorem common_probability_law_certifies_exact_source_route
    [MeasurableSpace HiddenState]
    (context : SemanticContext CommonProbabilityLaw.UnitSetting HiddenState Model Real Error
      HigherState HigherObservable)
    (distribution : MeasureTheory.Measure HiddenState)
    (normalized : distribution Set.univ = 1) :
    routedArgument.RouteSemanticallyCertified
      (context.withCommonProbabilityLaw distribution).interpretAtom .exactContradiction := by
  apply (context.withCommonProbabilityLaw distribution).exact_contradiction_route_is_semantically_realized
  · intro a b
    rfl
  · rfl
  · exact context.framework.common_law_singlet_formula_gives_perfect_anticorrelation distribution
  · exact context.framework.common_law_perfect_anticorrelation_forces_opposition distribution
  · exact context.framework.common_law_opposition_gives_single_response_form distribution
  · exact context.framework.common_law_single_response_form_has_average_representation
      distribution normalized
  · exact context.framework.common_law_singlet_violation_calculation distribution

/-- The original physical interpretation still needs the actual experiment and
its stronger instantaneous/Lorentz-direction bridges. Integral definitions and
local-average conversion are now derived from response measurability. -/
theorem common_probability_law_certifies_physical_source_route
    [MeasurableSpace HiddenState]
    (context : SemanticContext CommonProbabilityLaw.UnitSetting HiddenState Model Real Error
      HigherState HigherObservable)
    (distribution : MeasureTheory.Measure HiddenState)
    (normalized : distribution Set.univ = 1)
    (measurable : ∀ a b,
      MeasureTheory.AEStronglyMeasurable (fun state =>
        BellFramework.singleSpinOutcomeValue ((context.framework.bipartiteResponses context.candidateModel).left
          a b state)) distribution ∧
      MeasureTheory.AEStronglyMeasurable (fun state =>
        BellFramework.singleSpinOutcomeValue ((context.framework.bipartiteResponses context.candidateModel).right
          a b state)) distribution)
    (experiment : context.separatedSingletExperiment)
    (separatedInfluenceIsInstantaneous :
      context.framework.SeparatedInfluenceIsInstantaneous context.separatedSingletExperiment)
    (lorentzCausalDirection : context.framework.LorentzInvariantInfluencePreservesCausalDirection) :
    routedArgument.RouteSemanticallyCertified
      (context.withCommonProbabilityLaw distribution).interpretAtom .physicalConclusion := by
  apply (context.withCommonProbabilityLaw distribution).physical_conclusion_route_is_semantically_realized
  · exact context.common_probability_law_certifies_exact_source_route distribution normalized
  · exact experiment
  · exact context.framework.common_law_bipartite_correlation_definition
      distribution context.candidateModel measurable
  · exact context.framework.common_law_factorization_converts_bipartite_average distribution
  · exact separatedInfluenceIsInstantaneous
  · exact lorentzCausalDirection

end SemanticContext

end PhysicsLogic.Papers.Bell1964
