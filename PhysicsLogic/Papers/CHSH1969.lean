import PhysicsLogic.Framework.DeterministicLocalResponse
import PhysicsLogic.Papers.CHSH1969.CountingRates
import PhysicsLogic.Paradigm.Locality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Clauser-Horne-Shimony-Holt 1969

This file formalizes the argument of the original PRL article. The generalized
Bell inequality and its counting-rate translation are represented separately,
because the latter requires an additional detector assumption. The prior
experiments, quantum counting-rate calculation, apparatus criterion, and
detector caveat remain distinct paper-local routes.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.CHSH1969

universe uSetting uHiddenState uModel uExperiment uPartition

inductive Outcome where
  | plus
  | minus
deriving DecidableEq, Repr

inductive Cascade where
  | zeroOneZero
  | zeroOneOne
deriving DecidableEq, Repr

inductive CHSHLocalResponseTheory where
  | localDeterministicHiddenVariableAccount

/--
Typed token for CHSH's page-881 deterministic local-response derivation.
The constructor records the locally carried shared-information reading of
`lambda`; the raw source relation below supplies the propositions.
-/
inductive CHSHDeterministicLocalResponseDerivation where
  | locallyCarriedSharedInformationResponses
deriving DecidableEq, Repr

/-- Deterministic local response functions `A(a, lambda)` and `B(b, lambda)`. -/
abbrev LocalResponses
    (Setting : Type uSetting) (HiddenState : Type uHiddenState) :=
  PhysicsLogic.Framework.DeterministicLocalResponse.LocalResponses
    Setting HiddenState Outcome

/--
Unrestricted bipartite responses before the locality requirement is imposed.
-/
abbrev BipartiteResponses
    (Setting : Type uSetting) (HiddenState : Type uHiddenState) :=
  PhysicsLogic.Framework.DeterministicLocalResponse.BipartiteResponses
    Setting HiddenState Outcome

/--
Paper-local physical data and proposition-valued predicates for the 1969
experiment proposal.
-/
structure ExperimentalFramework
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Model : Type uModel)
    (Experiment : Type uExperiment)
    (Partition : Type uPartition) where
  removedPolarizer : Setting
  wuShaknov : Experiment
  kocherCommins : Experiment
  proposedExperiment : Experiment

  bipartiteResponses : Model → BipartiteResponses Setting HiddenState
  correlation : Model → Setting → Setting → Real
  differenceCorrelation : Model → Real → Real
  coincidenceRate : Experiment → Setting → Setting → Real
  differenceCoincidenceRate : Experiment → Real → Real
  leftSingleRate : Experiment → Real
  rightSingleRate : Experiment → Real
  noPolarizerRate : Experiment → Real
  acceptanceHalfAngle : Experiment → Real
  maximumPolarizerEfficiency : Experiment → Real
  acceptanceFactor : Cascade → Real → Real
  leftMaximumPolarizerEfficiency : Experiment → Real
  leftMinimumPolarizerEfficiency : Experiment → Real
  rightMaximumPolarizerEfficiency : Experiment → Real
  rightMinimumPolarizerEfficiency : Experiment → Real
  acceptanceGeometryOne : Real → Real
  acceptanceGeometryTwo : Real → Real
  acceptanceGeometryThree : Real → Real

  correlatedPairEnsemble : Experiment → Prop
  adjustableApparatusParameters : Experiment → Prop
  eachParticleSelectsExactlyOneBinaryChannel : Experiment → Prop
  hiddenInformationCarriedLocallyByParticles : Model → Prop
  hiddenStateDistributionNormalized : Model → Prop
  hiddenStateDistributionIndependentOfSettings : Model → Prop
  correlationIsHiddenAverage : Model → Prop

  emergenceIsPositiveChannel : Experiment → Prop
  removedPolarizerForcesEmergence : Experiment → Prop
  jointDetectionGivenEmergenceIndependentOfSettings : Experiment → Prop
  incidentFluxIndependentOfSettings : Experiment → Prop
  coincidenceRateProportionalToJointEmergence : Experiment → Prop

  controlledCalibrationHasPairHiddenDistribution : Experiment → Prop
  detectorBridgeIndependentlyEstablished : Experiment → Prop
  pathologicalDetectorResponseRequired : Experiment → Prop

  usesComptonPolarimetry : Experiment → Prop
  hasIntrinsicBinaryDecision : Experiment → Prop
  partitionDefinesBinaryDecision : Experiment → Partition → Prop
  partitionViolatesCountingInequality : Experiment → Partition → Prop
  comptonDirectionStronglyTracksPolarization : Experiment → Prop
  usesDirectLinearPolarizers : Experiment → Prop
  polarizersEfficientEnough : Experiment → Prop
  measuredOrientationsSufficient : Experiment → Prop
  dataSufficientToTestInequality : Experiment → Prop
  countingInequalityApplicable : Experiment → Prop

  electricDipoleCascadeAvailable : Experiment → Cascade → Prop
  quantumCountingRateFormula : Experiment → Cascade → Prop
  selectedAnglesArePaperOptimum : Cascade → Prop
  selectedAnglesUseOnlyTwoRelativeOrientations : Cascade → Prop
  quantumRatesViolateCountingInequality : Experiment → Cascade → Prop
  negligibleMinimumTransmission : Experiment → Prop
  equalMaximumPolarizerEfficiencies : Experiment → Prop
  apparatusCriterionSatisfied : Experiment → Cascade → Prop
  feasibleWithUncoatedCalcite : Experiment → Prop
  coatingPermitsLargerAcceptanceAndRate : Experiment → Prop
  experimentDiscriminatesPredictions : Experiment → Cascade → Prop

namespace ExperimentalFramework

variable
  {Setting : Type uSetting}
  {HiddenState : Type uHiddenState}
  {Model : Type uModel}
  {Experiment : Type uExperiment}
  {Partition : Type uPartition}

/--
The unrestricted responses factor through functions of the local setting and
the shared hidden state only.
-/
def LocalResponsesFactorize
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState) : Prop :=
  PhysicsLogic.Framework.DeterministicLocalResponse.Factorizes
    (framework.bipartiteResponses model) responses

/--
Raw source premises for CHSH's deterministic local-response explanation.
The local response form and nonvacuous domain are retained together with the
locally carried hidden information and the normalized, setting-independent
hidden-state distribution used on page 881. The relation stores no shared
established endpoint, correlation average, inequality, detector assumption,
or experimental verdict.
-/
def chshDeterministicLocalResponseDerivationObtains
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState) :
    CHSHDeterministicLocalResponseDerivation -> Prop
  | .locallyCarriedSharedInformationResponses =>
      framework.LocalResponsesFactorize model responses ∧
        PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
          Setting HiddenState ∧
          framework.hiddenInformationCarriedLocallyByParticles model ∧
            framework.hiddenStateDistributionNormalized model ∧
              framework.hiddenStateDistributionIndependentOfSettings model

def HasLocalResponseForm
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) : Prop :=
  ∃ responses : LocalResponses Setting HiddenState,
    framework.LocalResponsesFactorize model responses

/--
The deterministic responses induce the generic possibility relation of the
shared locality paradigm.
-/
def responsePossibility
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) :
    PhysicsLogic.Paradigm.Locality.BipartiteResponse
      Setting Outcome HiddenState :=
  PhysicsLogic.Framework.DeterministicLocalResponse.responsePossibility
    (framework.bipartiteResponses model)

theorem local_responses_make_factorization_route_applicable
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses) :
    PhysicsLogic.Framework.DeterministicLocalResponse.FactorizationRouteApplicable
      (framework.bipartiteResponses model) responses :=
  PhysicsLogic.Framework.DeterministicLocalResponse.factorization_makes_route_applicable
    (framework.bipartiteResponses model) responses factorizes

theorem local_responses_establish_deterministic_local_response
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState) :
    PhysicsLogic.Framework.DeterministicLocalResponse.EstablishedDeterministicLocalResponse
      (framework.bipartiteResponses model) responses :=
  PhysicsLogic.Framework.DeterministicLocalResponse.applicable_route_establishes_deterministic_local_response
    (framework.bipartiteResponses model) responses
      domain
      (framework.local_responses_make_factorization_route_applicable
        model responses factorizes)

/--
CHSH's exact local functional form and a nontrivial response domain realize
the ordinary shared structural explanation. The endpoint is deliberately
separate from the averaged correlation and generalized Bell inequality.
-/
theorem
    local_responses_realize_structural_deterministic_local_response_explanation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState) :
    PhysicsLogic.Framework.DeterministicLocalResponse.DirectStructuralDeterministicLocalResponseExplanationAt
      (framework.bipartiteResponses model) responses :=
  PhysicsLogic.Framework.DeterministicLocalResponse.factorization_and_domain_realize_structural_deterministic_local_response_explanation
    (framework.bipartiteResponses model) responses domain
      (framework.local_responses_make_factorization_route_applicable
        model responses factorizes)

/--
The typed locally carried-information source reconstructs the raw shared
factorization route instead of storing a completed shared response endpoint.
-/
theorem
    chsh_deterministic_local_response_source_derivation_makes_shared_route_applicable
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (source :
      framework.chshDeterministicLocalResponseDerivationObtains
        model responses .locallyCarriedSharedInformationResponses) :
    PhysicsLogic.Framework.DeterministicLocalResponse.FactorizationRouteApplicable
      (framework.bipartiteResponses model) responses :=
  framework.local_responses_make_factorization_route_applicable
    model responses source.1

/--
CHSH's locally carried-information derivation realizes the source-sensitive
shared explanation without consuming an established response wrapper.
-/
theorem
    chsh_source_inputs_realize_source_structural_deterministic_local_response_explanation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (source :
      framework.chshDeterministicLocalResponseDerivationObtains
        model responses .locallyCarriedSharedInformationResponses) :
    PhysicsLogic.Framework.DeterministicLocalResponse.DirectSourceStructuralDeterministicLocalResponseExplanationAt
      (framework.bipartiteResponses model) responses
        .locallyCarriedSharedInformationResponses
          (framework.chshDeterministicLocalResponseDerivationObtains
            model responses) :=
  PhysicsLogic.Framework.DeterministicLocalResponse.source_derivation_factorization_and_domain_realize_source_structural_deterministic_local_response_explanation
    (framework.bipartiteResponses model) responses
      .locallyCarriedSharedInformationResponses
      (framework.chshDeterministicLocalResponseDerivationObtains
        model responses)
      source source.2.1
      (framework
        |>.chsh_deterministic_local_response_source_derivation_makes_shared_route_applicable
          model responses source)

theorem local_responses_realize_every_shared_claim
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState) :
    ∀ claim,
      PhysicsLogic.Framework.DeterministicLocalResponse.DeterministicLocalResponseClaimHoldsAt
        (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseCalculationModelAt
          (framework.bipartiteResponses model) responses)
        claim :=
  PhysicsLogic.Framework.DeterministicLocalResponse.established_response_realizes_every_shared_claim
    (framework.local_responses_establish_deterministic_local_response
      model responses factorizes domain)

theorem local_responses_realize_generic_factorization
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState)
    (hiddenState : HiddenState) :
    (framework.responsePossibility model).FactorizesAt hiddenState :=
  PhysicsLogic.Framework.DeterministicLocalResponse.established_response_exposes_generic_factorization
    (framework.bipartiteResponses model) responses
      (framework.local_responses_establish_deterministic_local_response
        model responses factorizes domain)
      hiddenState

/--
Page 881: CHSH identifies `lambda` with information shared during past contact,
carried locally by the separated particles, and used by the deterministic
functions `A(a, lambda)` and `B(b, lambda)`. At fixed settings, an explicitly
supplied hidden-state value therefore support-screens the two outcomes. This
does not assert probabilistic conditional independence after averaging over
the hidden-state distribution.
-/
theorem localized_hidden_information_realizes_common_cause_support_screening
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState)
    (hiddenState : HiddenState)
    (leftSetting rightSetting : Setting) :
    (PhysicsLogic.Framework.DeterministicLocalResponse.supportScreeningContext
        (framework.bipartiteResponses model) responses
      |>.HasSupportScreenedCommonCauseAt
        (leftSetting, rightSetting)) :=
  PhysicsLogic.Framework.DeterministicLocalResponse.established_response_exposes_common_cause_support_screening
    (framework.bipartiteResponses model) responses
      (framework.local_responses_establish_deterministic_local_response
        model responses factorizes domain)
      hiddenState leftSetting rightSetting

theorem local_responses_have_rectangular_joint_support
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState)
    (hiddenState : HiddenState) :
    (framework.responsePossibility model).RectangularAt hiddenState :=
  PhysicsLogic.Framework.DeterministicLocalResponse.established_response_has_rectangular_joint_support
      (framework.bipartiteResponses model)
      responses
      (framework.local_responses_establish_deterministic_local_response
        model responses factorizes domain)
      hiddenState

/--
Page 881: the deterministic local-response premise has total joint support and
is no-signalling at the level of possible outcomes. The conclusion does not
replace the stronger local factorization used in the CHSH inequality.
-/
theorem local_responses_realize_total_no_signalling_support
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState)
    (hiddenState : HiddenState) :
    (framework.responsePossibility model).TotalJointSupportAt hiddenState ∧
      (framework.responsePossibility model).NoSignallingAt hiddenState := by
  let established :=
    framework.local_responses_establish_deterministic_local_response
      model responses factorizes domain
  exact
    ⟨PhysicsLogic.Framework.DeterministicLocalResponse.established_response_has_total_joint_support
        (framework.bipartiteResponses model) responses established hiddenState,
      PhysicsLogic.Framework.DeterministicLocalResponse.established_response_has_no_signalling_support
        (framework.bipartiteResponses model) responses established hiddenState⟩

/-
Source: original paper p. 881. One actual adjustable-parameter pair, a
distinct alternative setting, and one shared hidden-information value lambda
exercise the deterministic functions `A(a, lambda)` and `B(b, lambda)`.
The resulting support statement remains distinct from the normalized
setting-independent hidden-state average.
-/
theorem local_responses_exhibit_nonvacuous_shared_factorization
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (leftSetting rightSetting : Setting)
    (alternativeSetting : Setting)
    (distinctSettings : leftSetting ≠ alternativeSetting)
    (hiddenState : HiddenState) :
    (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseCalculationModelAt
        (framework.bipartiteResponses model) responses)
      |>.NonvacuousDeterministicLocalResponseAt :=
  PhysicsLogic.Framework.DeterministicLocalResponse.established_response_with_witnesses_exhibits_nonvacuous_local_factorization
      (framework.bipartiteResponses model) responses
        (framework.local_responses_establish_deterministic_local_response
          model responses factorizes
            ⟨⟨hiddenState⟩, leftSetting, alternativeSetting,
              distinctSettings⟩)
        leftSetting rightSetting alternativeSetting distinctSettings
        hiddenState

def GeneralizedBellSetup
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment) : Prop :=
  framework.correlatedPairEnsemble experiment ∧
    framework.adjustableApparatusParameters experiment ∧
      framework.eachParticleSelectsExactlyOneBinaryChannel experiment ∧
        framework.hiddenInformationCarriedLocallyByParticles model ∧
          framework.HasLocalResponseForm model ∧
            framework.hiddenStateDistributionNormalized model ∧
              framework.hiddenStateDistributionIndependentOfSettings model ∧
                framework.correlationIsHiddenAverage model

/--
The containing hidden-variable account and selected experiment before the
local-response factorization claim is supplied.
-/
def DeterministicLocalResponseModelSetup
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment) : Prop :=
  framework.correlatedPairEnsemble experiment ∧
    framework.adjustableApparatusParameters experiment ∧
      framework.eachParticleSelectsExactlyOneBinaryChannel experiment ∧
        framework.hiddenInformationCarriedLocallyByParticles model ∧
          framework.hiddenStateDistributionNormalized model ∧
            framework.hiddenStateDistributionIndependentOfSettings model ∧
              framework.correlationIsHiddenAverage model

theorem generalized_bell_setup_exposes_response_model_setup
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    {model : Model}
    {experiment : Experiment}
    (setup : framework.GeneralizedBellSetup model experiment) :
    framework.DeterministicLocalResponseModelSetup model experiment := by
  rcases setup with
    ⟨correlated, adjustable, binaryChannels, hiddenInformation,
      _localForm, normalized, settingIndependent, hiddenAverage⟩
  exact
    ⟨correlated, adjustable, binaryChannels, hiddenInformation,
      normalized, settingIndependent, hiddenAverage⟩

/--
The response calculation grounded below is exactly CHSH's unrestricted
two-apparatus response pair together with the proposed local functions.
-/
theorem deterministic_local_response_model_retains_paper_semantics
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState) :
    PhysicsLogic.Framework.DeterministicLocalResponse.SelectedDeterministicLocalResponseModelAt
      (framework.bipartiteResponses model) responses
      (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseCalculationModelAt
        (framework.bipartiteResponses model) responses) :=
  rfl

theorem chsh_inputs_realize_selected_deterministic_response_setup
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (responses : LocalResponses Setting HiddenState)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState) :
    PhysicsLogic.Framework.DeterministicLocalResponse.SelectedDeterministicLocalResponseSetupAt
      (framework.bipartiteResponses model) responses
      (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseCalculationModelAt
        (framework.bipartiteResponses model) responses) :=
  ⟨framework.deterministic_local_response_model_retains_paper_semantics
      model responses,
    domain⟩

/--
CHSH's paper-local interpretation distinguishes the deterministic response
calculation from the local hidden-variable account using it and from the
correlated two-channel experiment it represents. Hidden information,
normalization, setting independence, and hidden-state averaging remain on the
theory side. Pair production, adjustable apparatus parameters, and binary
channels remain on the experimental side.

Primary-source anchors: the assumptions preceding equation (1a) and the
description of the proposed optical experiment preceding equations (3)-(4).
-/
def toDeterministicLocalResponseInterpretation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (experiment : Experiment)
    (_responses : LocalResponses Setting HiddenState) :
    PhysicsLogic.Framework.DeterministicLocalResponse.DeterministicLocalResponseInterpretation
      CHSHLocalResponseTheory Experiment Setting HiddenState Outcome where
  theoryUsesDeterministicLocalResponseModel := fun theory _calculation =>
    theory = .localDeterministicHiddenVariableAccount ∧
      framework.hiddenInformationCarriedLocallyByParticles model ∧
        framework.hiddenStateDistributionNormalized model ∧
          framework.hiddenStateDistributionIndependentOfSettings model ∧
            framework.correlationIsHiddenAverage model
  deterministicLocalResponseModelRepresentsWorld := fun _calculation world =>
    world = experiment ∧
      framework.correlatedPairEnsemble experiment ∧
        framework.adjustableApparatusParameters experiment ∧
          framework.eachParticleSelectsExactlyOneBinaryChannel experiment
  theoryClaim := fun _ calculation claim =>
    PhysicsLogic.Framework.DeterministicLocalResponse.DeterministicLocalResponseClaimHoldsAt
      calculation claim
  physicalClaim := fun _ calculation claim =>
    PhysicsLogic.Framework.DeterministicLocalResponse.DeterministicLocalResponseClaimHoldsAt
      calculation claim

theorem chsh_local_response_model_inputs_establish_theory_model_grounding
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (experiment : Experiment)
    (responses : LocalResponses Setting HiddenState)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState)
    (setup :
      framework.DeterministicLocalResponseModelSetup model experiment) :
    PhysicsLogic.Framework.DeterministicLocalResponse.TheoryModelGroundingAt
      (framework.toDeterministicLocalResponseInterpretation
        model experiment responses)
      .localDeterministicHiddenVariableAccount
      experiment
      (framework.bipartiteResponses model)
      responses := by
  rcases setup with
    ⟨correlated, adjustable, binaryChannels, hiddenInformation,
      normalized, settingIndependent, hiddenAverage⟩
  let interpretation :=
    framework.toDeterministicLocalResponseInterpretation
      model experiment responses
  let calculation :=
    PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseCalculationModelAt
      (framework.bipartiteResponses model) responses
  have theoryUse :
      interpretation.theoryUsesDeterministicLocalResponseModel
        .localDeterministicHiddenVariableAccount calculation :=
    ⟨rfl, hiddenInformation, normalized, settingIndependent, hiddenAverage⟩
  have represents :
      interpretation.deterministicLocalResponseModelRepresentsWorld
        calculation experiment :=
    ⟨rfl, correlated, adjustable, binaryChannels⟩
  apply
    PhysicsLogic.Framework.DeterministicLocalResponse.theory_model_inputs_establish_grounding
        interpretation .localDeterministicHiddenVariableAccount experiment
        (framework.bipartiteResponses model) responses calculation
  · exact
      framework.chsh_inputs_realize_selected_deterministic_response_setup
        model responses domain
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem local_response_route_establishes_theory_model_grounded_response
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (experiment : Experiment)
    (responses : LocalResponses Setting HiddenState)
    (factorizes : framework.LocalResponsesFactorize model responses)
    (domain :
      PhysicsLogic.Framework.DeterministicLocalResponse.NontrivialResponseDomain
        Setting HiddenState)
    (setup : framework.GeneralizedBellSetup model experiment) :
    PhysicsLogic.Framework.DeterministicLocalResponse.TheoryModelGroundedDeterministicLocalResponseAt
      (framework.toDeterministicLocalResponseInterpretation
        model experiment responses)
      .localDeterministicHiddenVariableAccount
      experiment
      (framework.bipartiteResponses model)
      responses := by
  exact
    PhysicsLogic.Framework.DeterministicLocalResponse.established_response_and_grounding_establish_grounded_response
      (framework.toDeterministicLocalResponseInterpretation
        model experiment responses)
      (framework.local_responses_establish_deterministic_local_response
        model responses factorizes domain)
      (framework.chsh_local_response_model_inputs_establish_theory_model_grounding
        model experiment responses domain
          (framework.generalized_bell_setup_exposes_response_model_setup
            setup))

theorem grounded_local_response_route_transfers_every_shared_claim
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model)
    (experiment : Experiment)
    (responses : LocalResponses Setting HiddenState)
    (grounded :
      PhysicsLogic.Framework.DeterministicLocalResponse.TheoryModelGroundedDeterministicLocalResponseAt
        (framework.toDeterministicLocalResponseInterpretation
          model experiment responses)
        .localDeterministicHiddenVariableAccount
        experiment
        (framework.bipartiteResponses model)
        responses) :
    ∀ claim,
      (PhysicsLogic.Framework.DeterministicLocalResponse.toTheoryModelContext
          (framework.toDeterministicLocalResponseInterpretation
            model experiment responses)
          (framework.bipartiteResponses model) responses
        |>.theoryEntails
          (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseTheoryAt
            CHSHLocalResponseTheory.localDeterministicHiddenVariableAccount
            (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseCalculationModelAt
              (framework.bipartiteResponses model) responses))
          claim ()) ∧
        (PhysicsLogic.Framework.DeterministicLocalResponse.toTheoryModelContext
          (framework.toDeterministicLocalResponseInterpretation
            model experiment responses)
          (framework.bipartiteResponses model) responses
        |>.trueIn
          (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseWorldAt
            experiment
            (PhysicsLogic.Framework.DeterministicLocalResponse.deterministicLocalResponseCalculationModelAt
              (framework.bipartiteResponses model) responses))
          claim ()) :=
  PhysicsLogic.Framework.DeterministicLocalResponse.grounded_response_transfers_all_claims
    grounded

/-- The imperfect reference correlation `P(b',b)=1-delta`, with `0≤delta≤1`. -/
def ImperfectReferenceCorrelation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (bPrime b : Setting) (delta : Real) : Prop :=
  framework.correlation model bPrime b = 1 - delta ∧
    0 ≤ delta ∧ delta ≤ 1

/-- CHSH equation (1a). -/
def SatisfiesGeneralizedBellInequality
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (a b c bPrime : Setting) : Prop :=
  |framework.correlation model a b -
      framework.correlation model a c| ≤
    2 - framework.correlation model bPrime b -
      framework.correlation model bPrime c

/-- The imported hidden-state integration and dichotomic algebra for (1a). -/
def GeneralizedBellCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment)
    (a b c bPrime : Setting) (delta : Real) : Prop :=
  framework.GeneralizedBellSetup model experiment →
    framework.ImperfectReferenceCorrelation model bPrime b delta →
      framework.SatisfiesGeneralizedBellInequality model a b c bPrime

theorem local_hidden_variables_with_imperfect_correlation_obey_equation_1a
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment)
    (a b c bPrime : Setting) (delta : Real)
    (setup : framework.GeneralizedBellSetup model experiment)
    (reference :
      framework.ImperfectReferenceCorrelation model bPrime b delta)
    (calculation :
      framework.GeneralizedBellCalculation
        model experiment a b c bPrime delta) :
    framework.SatisfiesGeneralizedBellInequality model a b c bPrime :=
  calculation setup reference

def DifferenceCorrelationRepresentation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (a b c bPrime : Setting)
    (alpha beta gamma : Real) : Prop :=
  framework.correlation model a b =
      framework.differenceCorrelation model alpha ∧
    framework.correlation model a c =
      framework.differenceCorrelation model (alpha + beta) ∧
    framework.correlation model bPrime b =
      framework.differenceCorrelation model gamma ∧
    framework.correlation model bPrime c =
      framework.differenceCorrelation model (beta + gamma)

/-- CHSH equation (1b). -/
def SatisfiesDifferenceBellInequality
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (alpha beta gamma : Real) : Prop :=
  |framework.differenceCorrelation model alpha -
      framework.differenceCorrelation model (alpha + beta)| ≤
    2 - framework.differenceCorrelation model gamma -
      framework.differenceCorrelation model (beta + gamma)

theorem difference_dependence_specializes_equation_1a_to_equation_1b
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (a b c bPrime : Setting)
    (alpha beta gamma : Real)
    (inequality :
      framework.SatisfiesGeneralizedBellInequality model a b c bPrime)
    (representation :
      framework.DifferenceCorrelationRepresentation
        model a b c bPrime alpha beta gamma) :
    framework.SatisfiesDifferenceBellInequality
      model alpha beta gamma := by
  rcases representation with ⟨hab, hac, hbb, hbc⟩
  simpa [SatisfiesGeneralizedBellInequality,
    SatisfiesDifferenceBellInequality, hab, hac, hbb, hbc] using inequality

def DetectorAndFluxBridge
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) : Prop :=
  framework.emergenceIsPositiveChannel experiment ∧
    framework.removedPolarizerForcesEmergence experiment ∧
    framework.jointDetectionGivenEmergenceIndependentOfSettings experiment ∧
    framework.incidentFluxIndependentOfSettings experiment ∧
    framework.coincidenceRateProportionalToJointEmergence experiment

def countingRateData
    (framework : ExperimentalFramework Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment) : CountingRateData Setting where
  removed := framework.removedPolarizer
  correlation := framework.correlation model
  coincidence := framework.coincidenceRate experiment
  reference := framework.noPolarizerRate experiment
  leftConstant := framework.leftSingleRate experiment
  rightConstant := framework.rightSingleRate experiment

/-- The setting-dependent rate/correlation identity preceding equation (2a). -/
def CorrelationRateIdentity
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment) : Prop :=
  (framework.countingRateData model experiment).CorrelationRateIdentity

/-- The displayed single-rate constants calibrate the four selected orientations. -/
def SelectedSinglePolarizerRates
    (framework : ExperimentalFramework Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment) (a b c bPrime : Setting) : Prop :=
  (framework.countingRateData model experiment).SelectedSingleRates a b c bPrime

/-- CHSH equation (2a), stated for the four selected settings. -/
def SatisfiesCountingRateInequality
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) (a b c bPrime : Setting) : Prop :=
  |framework.coincidenceRate experiment a b -
      framework.coincidenceRate experiment a c| +
      framework.coincidenceRate experiment bPrime b +
      framework.coincidenceRate experiment bPrime c -
      framework.leftSingleRate experiment -
      framework.rightSingleRate experiment ≤ 0

/--
The imported probability bookkeeping on pp. 881-882, before assuming constant
single-polarizer rates. It supplies no Bell bound or empirical calibration.
-/
def CountingRateTranslationCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment) : Prop :=
  framework.DetectorAndFluxBridge experiment →
    0 < framework.noPolarizerRate experiment →
      framework.CorrelationRateIdentity model experiment

theorem detector_bookkeeping_supplies_the_rate_identity
    (framework : ExperimentalFramework Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment)
    (bridge : framework.DetectorAndFluxBridge experiment)
    (positiveReference : 0 < framework.noPolarizerRate experiment)
    (calculation : framework.CountingRateTranslationCalculation
      model experiment) :
    framework.CorrelationRateIdentity model experiment :=
  calculation bridge positiveReference

theorem detector_and_flux_assumptions_translate_1a_to_counting_rates
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (model : Model) (experiment : Experiment)
    (a b c bPrime : Setting)
    (inequality :
      framework.SatisfiesGeneralizedBellInequality model a b c bPrime)
    (bridge : framework.DetectorAndFluxBridge experiment)
    (positiveReference : 0 < framework.noPolarizerRate experiment)
    (calculation :
      framework.CountingRateTranslationCalculation
        model experiment)
    (singles : framework.SelectedSinglePolarizerRates model experiment a b c bPrime) :
    framework.CorrelationRateIdentity model experiment ∧
      framework.SatisfiesCountingRateInequality
        experiment a b c bPrime := by
  have identity := calculation bridge positiveReference
  exact ⟨identity, CountingRateData.selected_marginals_translate_the_correlation_bound
    (framework.countingRateData model experiment) a b c bPrime
    positiveReference identity singles inequality⟩

def DifferenceRateRepresentation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) (a b c bPrime : Setting)
    (alpha beta gamma : Real) : Prop :=
  framework.coincidenceRate experiment a b =
      framework.differenceCoincidenceRate experiment alpha ∧
    framework.coincidenceRate experiment a c =
      framework.differenceCoincidenceRate experiment (alpha + beta) ∧
    framework.coincidenceRate experiment bPrime b =
      framework.differenceCoincidenceRate experiment gamma ∧
    framework.coincidenceRate experiment bPrime c =
      framework.differenceCoincidenceRate experiment (beta + gamma)

/-- CHSH equation (2b). -/
def SatisfiesDifferenceCountingRateInequality
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) (alpha beta gamma : Real) : Prop :=
  |framework.differenceCoincidenceRate experiment alpha -
      framework.differenceCoincidenceRate experiment (alpha + beta)| +
      framework.differenceCoincidenceRate experiment gamma +
      framework.differenceCoincidenceRate experiment (beta + gamma) -
      framework.leftSingleRate experiment -
      framework.rightSingleRate experiment ≤ 0

theorem difference_dependence_specializes_equation_2a_to_equation_2b
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) (a b c bPrime : Setting)
    (alpha beta gamma : Real)
    (inequality :
      framework.SatisfiesCountingRateInequality
        experiment a b c bPrime)
    (representation :
      framework.DifferenceRateRepresentation
        experiment a b c bPrime alpha beta gamma) :
    framework.SatisfiesDifferenceCountingRateInequality
      experiment alpha beta gamma := by
  rcases representation with ⟨hab, hac, hbb, hbc⟩
  simpa [SatisfiesCountingRateInequality,
    SatisfiesDifferenceCountingRateInequality, hab, hac, hbb, hbc] using
      inequality

def DetectorCaveatCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) : Prop :=
  framework.DetectorAndFluxBridge experiment →
    ¬framework.controlledCalibrationHasPairHiddenDistribution experiment →
      ¬framework.detectorBridgeIndependentlyEstablished experiment ∧
        framework.pathologicalDetectorResponseRequired experiment

theorem controlled_calibration_does_not_close_the_detector_caveat
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment)
    (bridge : framework.DetectorAndFluxBridge experiment)
    (differentDistribution :
      ¬framework.controlledCalibrationHasPairHiddenDistribution experiment)
    (calculation : framework.DetectorCaveatCalculation experiment) :
    ¬framework.detectorBridgeIndependentlyEstablished experiment ∧
      framework.pathologicalDetectorResponseRequired experiment :=
  calculation bridge differentDistribution

def WuShaknovSetup
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition) : Prop :=
  framework.usesComptonPolarimetry framework.wuShaknov ∧
    ¬framework.hasIntrinsicBinaryDecision framework.wuShaknov ∧
    ¬framework.comptonDirectionStronglyTracksPolarization framework.wuShaknov

def WuShaknovPartitionCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition) : Prop :=
  framework.WuShaknovSetup →
    (∀ partition,
      framework.partitionDefinesBinaryDecision framework.wuShaknov partition →
        ¬framework.partitionViolatesCountingInequality
          framework.wuShaknov partition) ∧
    ¬framework.dataSufficientToTestInequality framework.wuShaknov

theorem wu_shaknov_partitioning_cannot_violate_equation_2
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (setup : framework.WuShaknovSetup)
    (calculation : framework.WuShaknovPartitionCalculation) :
    (∀ partition,
      framework.partitionDefinesBinaryDecision framework.wuShaknov partition →
        ¬framework.partitionViolatesCountingInequality
          framework.wuShaknov partition) ∧
    ¬framework.dataSufficientToTestInequality framework.wuShaknov :=
  calculation setup

def KocherComminsSetup
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition) : Prop :=
  framework.usesDirectLinearPolarizers framework.kocherCommins ∧
    ¬framework.polarizersEfficientEnough framework.kocherCommins ∧
    ¬framework.measuredOrientationsSufficient framework.kocherCommins

def KocherComminsAssessmentCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (alpha beta gamma : Real) : Prop :=
  framework.SatisfiesDifferenceCountingRateInequality
      framework.kocherCommins alpha beta gamma →
    framework.KocherComminsSetup →
      framework.countingInequalityApplicable framework.kocherCommins ∧
        ¬framework.dataSufficientToTestInequality framework.kocherCommins

theorem kocher_commins_is_applicable_but_its_data_are_insufficient
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (alpha beta gamma : Real)
    (localBound :
      framework.SatisfiesDifferenceCountingRateInequality
        framework.kocherCommins alpha beta gamma)
    (setup : framework.KocherComminsSetup)
    (calculation :
      framework.KocherComminsAssessmentCalculation
        alpha beta gamma) :
    framework.countingInequalityApplicable framework.kocherCommins ∧
      ¬framework.dataSufficientToTestInequality framework.kocherCommins :=
  calculation localBound setup

/--
The signed factor used in equation (3): the 0-1-0 cascade uses F1, while the
0-1-1 cascade is obtained by replacing F1 with -F2.
-/
def equationThreeCascadeCorrelationFactor
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade) (halfAngle : Real) : Real :=
  match cascade with
  | .zeroOneZero =>
      framework.acceptanceFactor .zeroOneZero halfAngle
  | .zeroOneOne =>
      -framework.acceptanceFactor .zeroOneOne halfAngle

/--
Original p. 882, equation (3): after normalization by the no-polarizer rate,
the coincidence rate retains both polarizer transmission sums and
differences, the finite-aperture cascade factor, and cos(2 phi).
-/
def EquationThreeCoincidenceRateAt
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) (cascade : Cascade) : Prop :=
  ∀ relativeAngle,
    framework.differenceCoincidenceRate experiment relativeAngle /
        framework.noPolarizerRate experiment =
      (1 / 4 : Real) *
          (framework.rightMaximumPolarizerEfficiency experiment +
            framework.rightMinimumPolarizerEfficiency experiment) *
          (framework.leftMaximumPolarizerEfficiency experiment +
            framework.leftMinimumPolarizerEfficiency experiment) +
        (1 / 4 : Real) *
          (framework.leftMaximumPolarizerEfficiency experiment -
            framework.leftMinimumPolarizerEfficiency experiment) *
          (framework.rightMaximumPolarizerEfficiency experiment -
            framework.rightMinimumPolarizerEfficiency experiment) *
          framework.equationThreeCascadeCorrelationFactor cascade
            (framework.acceptanceHalfAngle experiment) *
          Real.cos (2 * relativeAngle)

/--
Original p. 882, equation (3): the one-polarizer counting rates retain the
separate left and right maximum/minimum transmission sums.
-/
def EquationThreeSingleRatesAt
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) : Prop :=
  framework.leftSingleRate experiment /
        framework.noPolarizerRate experiment =
      (1 / 2 : Real) *
        (framework.leftMaximumPolarizerEfficiency experiment +
          framework.leftMinimumPolarizerEfficiency experiment) ∧
    framework.rightSingleRate experiment /
        framework.noPolarizerRate experiment =
      (1 / 2 : Real) *
        (framework.rightMaximumPolarizerEfficiency experiment +
          framework.rightMinimumPolarizerEfficiency experiment)

/--
Original pp. 882-883: F1, F2, and G1-G3 retain the displayed finite-aperture
functions. F2 is stored as a positive aperture factor; the minus sign for the
0-1-1 cascade lives in equationThreeCascadeCorrelationFactor.
-/
def EquationThreeFiniteAcceptanceFunctionsAt
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition) : Prop :=
  (∀ halfAngle,
    framework.acceptanceFactor .zeroOneZero halfAngle =
      2 * framework.acceptanceGeometryOne halfAngle ^ 2 /
        (framework.acceptanceGeometryTwo halfAngle ^ 2 +
          (1 / 2 : Real) *
            framework.acceptanceGeometryThree halfAngle ^ 2)) ∧
    (∀ halfAngle,
      framework.acceptanceGeometryOne halfAngle =
        (1 / 4 : Real) *
          ((4 / 3 : Real) - Real.cos halfAngle +
            Real.sin halfAngle ^ 2 -
            (1 / 3 : Real) * Real.cos halfAngle ^ 3)) ∧
      (∀ halfAngle,
        framework.acceptanceGeometryTwo halfAngle =
          (2 / 3 : Real) -
            (1 / 3 : Real) *
              (Real.sin halfAngle ^ 2 + 2) *
              Real.cos halfAngle) ∧
        (∀ halfAngle,
          framework.acceptanceGeometryThree halfAngle =
            (4 / 3 : Real) - Real.cos halfAngle -
              (1 / 3 : Real) * Real.cos halfAngle ^ 3) ∧
          (∀ halfAngle,
            framework.acceptanceFactor .zeroOneOne halfAngle =
              2 * framework.acceptanceGeometryOne halfAngle ^ 2 /
                (2 * framework.acceptanceGeometryTwo halfAngle *
                    framework.acceptanceGeometryThree halfAngle +
                  (1 / 2 : Real) *
                    framework.acceptanceGeometryThree halfAngle ^ 2))

/--
The literal quantum-rate content of equation (3), including both cascade
aperture functions. The optical derivation remains an imported paper-local
calculation, but its displayed rate formulas are not an opaque label.
-/
def EquationThreeQuantumCountingRateFormulaAt
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) (cascade : Cascade) : Prop :=
  0 < framework.noPolarizerRate experiment ∧
    framework.EquationThreeCoincidenceRateAt experiment cascade ∧
      framework.EquationThreeSingleRatesAt experiment ∧
        framework.EquationThreeFiniteAcceptanceFunctionsAt

def QuantumRateCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade) : Prop :=
  framework.electricDipoleCascadeAvailable
      framework.proposedExperiment cascade →
    framework.quantumCountingRateFormula
        framework.proposedExperiment cascade →
      framework.selectedAnglesArePaperOptimum cascade →
        framework.EquationThreeQuantumCountingRateFormulaAt
            framework.proposedExperiment cascade ∧
          framework.selectedAnglesUseOnlyTwoRelativeOrientations cascade ∧
            framework.quantumRatesViolateCountingInequality
              framework.proposedExperiment cascade

/--
The imported quantum evaluation retains the literal p. 882 equation-(3)
counting-rate and finite-aperture formulas before its selected-angle outputs
are used.
-/
theorem quantum_rate_calculation_retains_equation_three_formula
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade)
    (cascadeAvailable :
      framework.electricDipoleCascadeAvailable
        framework.proposedExperiment cascade)
    (formula :
      framework.quantumCountingRateFormula
        framework.proposedExperiment cascade)
    (angles : framework.selectedAnglesArePaperOptimum cascade)
    (calculation : framework.QuantumRateCalculation cascade) :
    framework.EquationThreeQuantumCountingRateFormulaAt
      framework.proposedExperiment cascade :=
  (calculation cascadeAvailable formula angles).1

theorem quantum_rate_formula_at_selected_angles_violates_equation_2b
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade)
    (cascadeAvailable :
      framework.electricDipoleCascadeAvailable
        framework.proposedExperiment cascade)
    (formula :
      framework.quantumCountingRateFormula
        framework.proposedExperiment cascade)
    (angles : framework.selectedAnglesArePaperOptimum cascade)
    (calculation : framework.QuantumRateCalculation cascade) :
    framework.selectedAnglesUseOnlyTwoRelativeOrientations cascade ∧
      framework.quantumRatesViolateCountingInequality
        framework.proposedExperiment cascade :=
  (calculation cascadeAvailable formula angles).2

/-- Equation (4): `sqrt(2) F_j(theta) + 1 > 2 / epsilon_M`. -/
def SatisfiesPaperDesignCriterion
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (experiment : Experiment) (cascade : Cascade) : Prop :=
  Real.sqrt 2 *
      framework.acceptanceFactor cascade
        (framework.acceptanceHalfAngle experiment) + 1 >
    2 / framework.maximumPolarizerEfficiency experiment

def ApparatusDesignCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade) : Prop :=
  framework.quantumCountingRateFormula
      framework.proposedExperiment cascade →
    framework.EquationThreeQuantumCountingRateFormulaAt
        framework.proposedExperiment cascade →
    framework.selectedAnglesArePaperOptimum cascade →
      framework.negligibleMinimumTransmission framework.proposedExperiment →
        framework.equalMaximumPolarizerEfficiencies
            framework.proposedExperiment →
          framework.SatisfiesPaperDesignCriterion
              framework.proposedExperiment cascade →
            framework.apparatusCriterionSatisfied
                framework.proposedExperiment cascade ∧
              framework.feasibleWithUncoatedCalcite
                framework.proposedExperiment ∧
              framework.coatingPermitsLargerAcceptanceAndRate
                framework.proposedExperiment

theorem equation_4_supplies_the_decisive_apparatus_requirement
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade)
    (formula :
      framework.quantumCountingRateFormula
        framework.proposedExperiment cascade)
    (sourceFormula :
      framework.EquationThreeQuantumCountingRateFormulaAt
        framework.proposedExperiment cascade)
    (angles : framework.selectedAnglesArePaperOptimum cascade)
    (minimumTransmission :
      framework.negligibleMinimumTransmission framework.proposedExperiment)
    (equalEfficiencies :
      framework.equalMaximumPolarizerEfficiencies
        framework.proposedExperiment)
    (criterion :
      framework.SatisfiesPaperDesignCriterion
        framework.proposedExperiment cascade)
    (calculation : framework.ApparatusDesignCalculation cascade) :
    framework.apparatusCriterionSatisfied
        framework.proposedExperiment cascade ∧
      framework.feasibleWithUncoatedCalcite framework.proposedExperiment ∧
      framework.coatingPermitsLargerAcceptanceAndRate
        framework.proposedExperiment :=
  calculation formula sourceFormula angles minimumTransmission
    equalEfficiencies criterion

def DecisiveExperimentCalculation
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade) (alpha beta gamma : Real) : Prop :=
  framework.DetectorAndFluxBridge framework.proposedExperiment →
    framework.SatisfiesDifferenceCountingRateInequality
        framework.proposedExperiment alpha beta gamma →
      framework.quantumRatesViolateCountingInequality
          framework.proposedExperiment cascade →
        framework.apparatusCriterionSatisfied
            framework.proposedExperiment cascade →
          framework.experimentDiscriminatesPredictions
            framework.proposedExperiment cascade

theorem proposed_experiment_is_decisive_conditional_on_detector_bridge
    (framework :
      ExperimentalFramework
        Setting HiddenState Model Experiment Partition)
    (cascade : Cascade) (alpha beta gamma : Real)
    (bridge :
      framework.DetectorAndFluxBridge framework.proposedExperiment)
    (localBound :
      framework.SatisfiesDifferenceCountingRateInequality
        framework.proposedExperiment alpha beta gamma)
    (quantumViolation :
      framework.quantumRatesViolateCountingInequality
        framework.proposedExperiment cascade)
    (criterion :
      framework.apparatusCriterionSatisfied
        framework.proposedExperiment cascade)
    (calculation :
      framework.DecisiveExperimentCalculation
        cascade alpha beta gamma) :
    framework.experimentDiscriminatesPredictions
      framework.proposedExperiment cascade :=
  calculation bridge localBound quantumViolation criterion

namespace Countermodels

def settingDependentWeight : Bool → Unit → Real
  | false, _ => 1
  | true, _ => 2

def DistributionNormalizedAtEachSetting : Prop :=
  ∀ setting, 0 < settingDependentWeight setting ()

def DistributionIndependentOfSetting : Prop :=
  ∀ first second hidden,
    settingDependentWeight first hidden =
      settingDependentWeight second hidden

theorem normalization_does_not_imply_setting_independence :
    DistributionNormalizedAtEachSetting ∧
      ¬DistributionIndependentOfSetting := by
  constructor
  · intro setting
    cases setting <;> norm_num [settingDependentWeight]
  · intro independent
    have := independent false true ()
    norm_num [settingDependentWeight] at this

def imperfectCorrelation : Unit → Unit → Real :=
  fun _ _ => 1 / 2

def HasImperfectReferenceCorrelation : Prop :=
  imperfectCorrelation () () = 1 - 1 / 2

def HasPerfectReferenceCorrelation : Prop :=
  imperfectCorrelation () () = 1

theorem imperfect_correlation_does_not_imply_perfect_correlation :
    HasImperfectReferenceCorrelation ∧
      ¬HasPerfectReferenceCorrelation := by
  norm_num [HasImperfectReferenceCorrelation,
    HasPerfectReferenceCorrelation, imperfectCorrelation]

structure ReducedEquationThreeFormulaModel where
  noPolarizerRate : Real
  coincidenceRate : Real
  leftSingleRate : Real
  rightSingleRate : Real
  leftMaximumEfficiency : Real
  leftMinimumEfficiency : Real
  rightMaximumEfficiency : Real
  rightMinimumEfficiency : Real
  cascadeAcceptanceFactor : Real
  relativeAngle : Real

def HasNamedQuantumRateCalculation
    (model : ReducedEquationThreeFormulaModel) : Prop :=
  0 < model.noPolarizerRate ∧
    0 ≤ model.leftMinimumEfficiency ∧
      model.leftMinimumEfficiency ≤ model.leftMaximumEfficiency ∧
        model.leftMaximumEfficiency ≤ 1 ∧
          0 ≤ model.rightMinimumEfficiency ∧
            model.rightMinimumEfficiency ≤ model.rightMaximumEfficiency ∧
              model.rightMaximumEfficiency ≤ 1

def RetainsEquationThreeFormula
    (model : ReducedEquationThreeFormulaModel) : Prop :=
  model.coincidenceRate / model.noPolarizerRate =
      (1 / 4 : Real) *
          (model.rightMaximumEfficiency + model.rightMinimumEfficiency) *
          (model.leftMaximumEfficiency + model.leftMinimumEfficiency) +
        (1 / 4 : Real) *
          (model.leftMaximumEfficiency - model.leftMinimumEfficiency) *
          (model.rightMaximumEfficiency - model.rightMinimumEfficiency) *
          model.cascadeAcceptanceFactor *
          Real.cos (2 * model.relativeAngle) ∧
    model.leftSingleRate / model.noPolarizerRate =
      (1 / 2 : Real) *
        (model.leftMaximumEfficiency + model.leftMinimumEfficiency) ∧
    model.rightSingleRate / model.noPolarizerRate =
      (1 / 2 : Real) *
        (model.rightMaximumEfficiency + model.rightMinimumEfficiency)

def wrongEquationThreeFormulaModel : ReducedEquationThreeFormulaModel :=
  { noPolarizerRate := 1
    coincidenceRate := 0
    leftSingleRate := 0
    rightSingleRate := 0
    leftMaximumEfficiency := 1
    leftMinimumEfficiency := 0
    rightMaximumEfficiency := 1
    rightMinimumEfficiency := 0
    cascadeAcceptanceFactor := 1
    relativeAngle := 0 }

/--
A named quantum-rate calculation does not retain equation (3)'s normalized
coincidence coefficient, single-rate sums, or finite-aperture functions.
-/
theorem named_quantum_rate_calculation_does_not_supply_equation_three_formula :
    HasNamedQuantumRateCalculation wrongEquationThreeFormulaModel ∧
      ¬RetainsEquationThreeFormula wrongEquationThreeFormulaModel := by
  constructor
  · norm_num [HasNamedQuantumRateCalculation,
      wrongEquationThreeFormulaModel]
  · intro formulas
    have coincidence := formulas.1
    norm_num [RetainsEquationThreeFormula,
      wrongEquationThreeFormulaModel] at coincidence

def emergenceCorrelation : Unit → Unit → Real :=
  fun _ _ => 0

def inconsistentCountingRate : Unit → Unit → Real :=
  fun _ _ => 1

def EmergenceInequalityHolds : Prop :=
  |emergenceCorrelation () () - emergenceCorrelation () ()| ≤
    2 - emergenceCorrelation () () - emergenceCorrelation () ()

def CountingRateInequalityHolds : Prop :=
  |inconsistentCountingRate () () - inconsistentCountingRate () ()| +
      inconsistentCountingRate () () + inconsistentCountingRate () () -
      0 - 0 ≤ 0

theorem emergence_inequality_without_detector_bridge_does_not_control_rates :
    EmergenceInequalityHolds ∧ ¬CountingRateInequalityHolds := by
  norm_num [EmergenceInequalityHolds, CountingRateInequalityHolds,
    emergenceCorrelation, inconsistentCountingRate]

structure ReducedCHSHPriorDataModel where
  quantumCompatibleExperimentCount : Nat
  measuredRelativeOrientationCount : Nat
  appropriateRelativeOrientationCount : Nat
  removedPolarizerConfigurationCount : Nat
  maximumPolarizerEfficiency : Real
  requiredPolarizerEfficiency : Real

def PriorDataAgreeWithQuantumPredictions
    (model : ReducedCHSHPriorDataModel) : Prop :=
  0 < model.quantumCompatibleExperimentCount ∧
    0 < model.measuredRelativeOrientationCount

def PriorDataTestCountingInequality
    (model : ReducedCHSHPriorDataModel) : Prop :=
  2 ≤ model.appropriateRelativeOrientationCount ∧
    2 ≤ model.removedPolarizerConfigurationCount ∧
      model.requiredPolarizerEfficiency ≤
        model.maximumPolarizerEfficiency

def compatiblePriorDataWithoutCountingTest : ReducedCHSHPriorDataModel :=
  { quantumCompatibleExperimentCount := 2
    measuredRelativeOrientationCount := 2
    appropriateRelativeOrientationCount := 0
    removedPolarizerConfigurationCount := 0
    maximumPolarizerEfficiency := 1 / 2
    requiredPolarizerEfficiency := 9 / 10 }

theorem quantum_compatible_prior_data_need_not_test_local_hidden_variables :
    PriorDataAgreeWithQuantumPredictions
        compatiblePriorDataWithoutCountingTest ∧
      ¬PriorDataTestCountingInequality
        compatiblePriorDataWithoutCountingTest := by
  norm_num [PriorDataAgreeWithQuantumPredictions,
    PriorDataTestCountingInequality,
    compatiblePriorDataWithoutCountingTest]

structure ReducedCHSHApparatusModel where
  appropriateRelativeOrientationCount : Nat
  removedPolarizerConfigurationCount : Nat
  maximumPolarizerEfficiency : Real
  cascadeAcceptanceFactor : Real

def TwoRelativeOrientationsMeasured
    (model : ReducedCHSHApparatusModel) : Prop :=
  2 ≤ model.appropriateRelativeOrientationCount

def ApparatusEfficiencyCriterionSatisfied
    (model : ReducedCHSHApparatusModel) : Prop :=
  0 < model.maximumPolarizerEfficiency ∧
    Real.sqrt 2 * model.cascadeAcceptanceFactor + 1 >
      2 / model.maximumPolarizerEfficiency

def DecisiveExperimentEstablished
    (model : ReducedCHSHApparatusModel) : Prop :=
  TwoRelativeOrientationsMeasured model ∧
    2 ≤ model.removedPolarizerConfigurationCount ∧
      ApparatusEfficiencyCriterionSatisfied model

def twoOrientationsWithoutApparatusControl : ReducedCHSHApparatusModel :=
  { appropriateRelativeOrientationCount := 2
    removedPolarizerConfigurationCount := 2
    maximumPolarizerEfficiency := 1 / 2
    cascadeAcceptanceFactor := 0 }

theorem two_orientations_without_apparatus_control_are_not_decisive :
    TwoRelativeOrientationsMeasured
        twoOrientationsWithoutApparatusControl ∧
      ¬DecisiveExperimentEstablished
        twoOrientationsWithoutApparatusControl := by
  constructor
  · norm_num [TwoRelativeOrientationsMeasured,
      twoOrientationsWithoutApparatusControl]
  · rintro ⟨_orientations, _removedConfigurations, _positiveEfficiency,
      apparatusCriterion⟩
    norm_num [ApparatusEfficiencyCriterionSatisfied,
      twoOrientationsWithoutApparatusControl] at apparatusCriterion
    exact (by norm_num : ¬(4 : Real) < 1) apparatusCriterion

structure ReducedCHSHViolationModel where
  observedRateCombination : Real
  localCountingRateBound : Real
  leftDistantSettingDependence : Real
  rightDistantSettingDependence : Real
  jointDetectionSettingDependence : Real

def ObservedCountingRateViolation
    (model : ReducedCHSHViolationModel) : Prop :=
  model.localCountingRateBound < model.observedRateCombination

def LocalResponseFactorizationFailed
    (model : ReducedCHSHViolationModel) : Prop :=
  model.leftDistantSettingDependence ≠ 0 ∨
    model.rightDistantSettingDependence ≠ 0

def DetectorBridgeFailed
    (model : ReducedCHSHViolationModel) : Prop :=
  model.jointDetectionSettingDependence ≠ 0

def detectorDependenceWithLocalResponses : ReducedCHSHViolationModel :=
  { observedRateCombination := 1
    localCountingRateBound := 0
    leftDistantSettingDependence := 0
    rightDistantSettingDependence := 0
    jointDetectionSettingDependence := 1 }

theorem observed_violation_does_not_identify_which_assumption_failed :
    ObservedCountingRateViolation detectorDependenceWithLocalResponses ∧
      ¬LocalResponseFactorizationFailed
          detectorDependenceWithLocalResponses ∧
        DetectorBridgeFailed detectorDependenceWithLocalResponses := by
  norm_num [ObservedCountingRateViolation,
    LocalResponseFactorizationFailed, DetectorBridgeFailed,
    detectorDependenceWithLocalResponses]

end Countermodels

end ExperimentalFramework

end PhysicsLogic.Papers.CHSH1969
