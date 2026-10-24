import PhysicsLogic.Logic.Route

/-!
# Bell's 1964 EPR Argument

This auxiliary module records provenance and paper order for the
proposition-valued formalization in `PhysicsLogic.Papers.Bell1964`. It does not
replace Bell's inequality with CHSH.

The statistical-agreement atoms retain the necessary correlation prediction
used in equations (2)-(3), not every joint or marginal probability. The broader
source demand to reproduce all statistics is anchored without identifying it
with that necessary part; the common-law module checks this distinction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bell1964

open PhysicsLogic.Logic

inductive ScopeCase where
  | singleSpinMeasurements
  | selectedBipartiteCorrelations
  | fullSingletCorrelationWithDistantSettingDependence
deriving DecidableEq, Repr

inductive Atom where
  | separatedSpinSingletExperiment
  | equalSettingOutcomesPerfectlyAnticorrelated
  | sameComponentMeasurementAvailableForEveryChosenDirection
  | distantMagnetOrientationDoesNotAffectLocalResult
  | anyChosenRemoteSpinResultPredictableInAdvance
  | allPossibleSpinComponentResultsPredetermined
  | wavefunctionDoesNotDetermineIndividualResult
  | moreCompleteStateSpecificationPossible
  | hiddenParameterMayBeArbitraryCollection
  | outcomeFunctionsTakeValuesPlusOrMinusOne
  | candidateModelRealizesEPRPredeterminedResponses
  | eachOutcomeDependsOnlyOnLocalSettingAndHiddenState
  | hiddenStateDistributionNormalized
  | correlationHasLocalHiddenVariableFormEq2
  | singletCorrelationEqualsNegativeDotProductEq3
  | completionRetainsQuantumCorrelationPrediction
  | singleParticlePureSpinGeometry
  | singleParticleUniformHemisphereLaw
  | singleParticleRotatedSignResponseEq4
  | singleParticleBoundaryHasZeroWeight
  | singleParticleHemisphereAverageEq5
  | singleParticleRotationCalibrationEq6
  | singleParticleQuantumExpectationEq7
  | isotropicProductMixtureCorrelationEq11
  | hiddenVariableAccountExists (case : ScopeCase)
  | hiddenVariablesAloneAreNotExcluded
  | localityIsEssentialDifficulty
  | sameSettingSingletCorrelationEqualsMinusOne
  | oppositeOutcomesAlmostEverywhereEq13
  | correlationRewrittenUsingOneOutcomeFunctionEq14
  | singleResponseAverageObeysNormalizedPositiveLinearity
  | bellInequalityEq15
  | singletCorrelationViolatesBellInequality
  | exactLocalHiddenVariableRepresentationExists
  | averagedSettingCorrelationsIntroduced
  | uniformlyAccurateLocalApproximationExists
  | averagedApproximationEstimateEqs18To21
  | approximationErrorLowerBoundEq22
  | arbitrarilyCloseLocalApproximationExists
  | everyCompleteHermitianOperatorIsObservable
  | higherDimensionalSystemsContainAnalogousTwoDimensionalSubspaces
  | separablePredeterminationCompatibleWithAllQuantumStates
  | deterministicSupplementReproducesQuantumCorrelations
  | distantSettingCanInfluenceRemoteReading
  | influenceMustPropagateInstantaneously
  | lorentzInvariantInfluencePreservesCausalDirection
  | supplementedTheoryIsLorentzInvariant
  | quantumPredictionsMayHaveLimitedValidity
  | fastSettingChangeExperimentIsCrucial
deriving DecidableEq, Repr

inductive ClaimId where
  | experimentSetup
  | perfectAnticorrelation
  | matchingMeasurementAvailability
  | localityHypothesis
  | perfectPredictability
  | predeterminationInference
  | predeterminedOutcomes
  | wavefunctionIndividualLimitation
  | moreCompleteSpecification
  | hiddenParameterGenerality
  | binaryOutcomeFunctions
  | predeterminedResponseRealization
  | localOutcomeDependence
  | normalizedDistribution
  | localCorrelationForm
  | singletQuantumCorrelation
  | statisticalAgreementRequirement
  | singleParticlePureStateGeometry
  | singleParticleHemisphereLaw
  | singleParticleSignResponse
  | singleParticleZeroBoundary
  | singleParticleAverage
  | singleParticleRotationCalibration
  | singleParticleExpectation
  | singleParticleIllustration
  | restrictedCorrelationIllustration
  | isotropicProductMixtureComparison
  | nonlocalCorrelationIllustration
  | hiddenVariablesNotExcluded
  | localityEssential
  | sameSettingQuantumMinimum
  | outcomeOpposition
  | correlationRewrite
  | hiddenAverageLaws
  | bellInequality
  | quantumViolation
  | exactIncompatibility
  | averagedCorrelationSetup
  | uniformApproximationHypothesis
  | averagedApproximationEstimate
  | approximationLowerBound
  | arbitraryCloseApproximationImpossible
  | observabilityAssumption
  | twoDimensionalSubspaceReduction
  | higherDimensionalIncompatibility
  | deterministicSupplementCondition
  | remoteInfluenceRequired
  | instantaneousInfluence
  | lorentzCausalDirectionCriterion
  | lorentzIncompatibility
  | limitedValidityCaveat
  | fastSettingExperiment
deriving DecidableEq, Repr

inductive StepId where
  | specifyExperiment
  | statePerfectAnticorrelation
  | stateMatchingMeasurementAvailability
  | stateLocalityHypothesis
  | inferPerfectPredictability
  | formulatePredeterminationInference
  | inferPredeterminedOutcomes
  | stateWavefunctionLimitation
  | inferMoreCompleteSpecification
  | generalizeHiddenParameter
  | defineBinaryOutcomeFunctions
  | statePredeterminedResponseRealization
  | encodeLocalOutcomeDependence
  | normalizeHiddenDistribution
  | defineLocalCorrelation
  | stateSingletQuantumCorrelation
  | requireStatisticalAgreement
  | stateSingleParticlePureStateGeometry
  | stateSingleParticleHemisphereLaw
  | defineSingleParticleSignResponse
  | recordSingleParticleZeroBoundary
  | calculateSingleParticleAverage
  | calibrateSingleParticleRotation
  | deriveSingleParticleExpectation
  | constructSingleParticleModel
  | constructRestrictedCorrelationModel
  | calculateIsotropicProductMixture
  | constructNonlocalCorrelationModel
  | delimitHiddenVariableNoGo
  | identifyLocalityAsEssential
  | specializeSameSettingCorrelation
  | inferOutcomeOpposition
  | rewriteCorrelation
  | stateHiddenAverageLaws
  | deriveBellInequality
  | evaluateQuantumViolation
  | concludeExactIncompatibility
  | introduceAveragedCorrelations
  | supposeUniformApproximation
  | deriveAveragedEstimate
  | deriveApproximationLowerBound
  | concludeNonapproximability
  | stateObservabilityAssumption
  | reduceToTwoDimensionalSubspaces
  | generalizeIncompatibility
  | stateDeterministicSupplementCondition
  | inferRemoteInfluence
  | inferInstantaneousInfluence
  | stateLorentzCausalDirectionCriterion
  | inferLorentzIncompatibility
  | recordLimitedValidityCaveat
  | identifyFastSettingExperiment
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work := "J. S. Bell, On the Einstein Podolsky Rosen Paradox (1964)"
    locator := locator
    relation := relation }

def sectionI (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§I, p. 195, " ++ locator) relation

def sectionII (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§II, pp. 195-196, " ++ locator) relation

def sectionIII (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§III, pp. 196-197, " ++ locator) relation

def sectionIV (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§IV, pp. 197-199, " ++ locator) relation

def sectionV (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§V, p. 199, " ++ locator) relation

def sectionVI (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§VI, p. 199, " ++ locator) relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .experimentSetup
      formula := .atom .separatedSpinSingletExperiment
      role := .setupPremise
      sources :=
        [sectionII "two distinct oppositely moving spin-one-half particles in a singlet state"
          .directStatement] },
    { id := .perfectAnticorrelation
      formula := .atom .equalSettingOutcomesPerfectlyAnticorrelated
      role := .setupPremise
      sources :=
        [sectionII "equal-component measurements have opposite results"
          .directStatement] },
    { id := .matchingMeasurementAvailability
      formula :=
        .atom .sameComponentMeasurementAvailableForEveryChosenDirection
      role := .setupPremise
      sources :=
        [sectionII
          "any chosen component is addressed by measuring the same component on particle 1"
          .directStatement] },
    { id := .localityHypothesis
      formula := .atom .distantMagnetOrientationDoesNotAffectLocalResult
      role := .setupPremise
      sources :=
        [sectionII "remote magnet orientation does not influence the other result"
          .directStatement] },
    { id := .perfectPredictability
      formula := .atom .anyChosenRemoteSpinResultPredictableInAdvance
      role := .intermediate
      sources :=
        [sectionII "predict any chosen component by measuring the same component"
          .directStatement] },
    { id := .predeterminationInference
      formula :=
        .impl
          (Formula.conjunct
            [ .atom .equalSettingOutcomesPerfectlyAnticorrelated,
              .atom .distantMagnetOrientationDoesNotAffectLocalResult,
              .atom .anyChosenRemoteSpinResultPredictableInAdvance ])
          (.atom .allPossibleSpinComponentResultsPredetermined)
      role := .intermediate
      sources :=
        [sectionII "EPR inference from prediction and locality to predetermination"
          .normalizedStatement] },
    { id := .predeterminedOutcomes
      formula := .atom .allPossibleSpinComponentResultsPredetermined
      role := .intermediate
      sources :=
        [sectionII "the result of any such measurement must be predetermined"
          .directStatement] },
    { id := .wavefunctionIndividualLimitation
      formula := .atom .wavefunctionDoesNotDetermineIndividualResult
      role := .setupPremise
      sources :=
        [sectionII "the initial wavefunction does not determine an individual result"
          .directStatement] },
    { id := .moreCompleteSpecification
      formula := .atom .moreCompleteStateSpecificationPossible
      role := .intermediate
      sources :=
        [sectionII "predetermination implies a more complete state specification"
          .directStatement] },
    { id := .hiddenParameterGenerality
      formula := .atom .hiddenParameterMayBeArbitraryCollection
      role := .termDefinition
      sources :=
        [sectionII "lambda may be one variable, a set, or a set of functions"
          .directStatement] },
    { id := .binaryOutcomeFunctions
      formula := .atom .outcomeFunctionsTakeValuesPlusOrMinusOne
      role := .termDefinition
      sources := [sectionII "A(a,lambda), B(b,lambda)=±1, eq. (1)" .directStatement] },
    { id := .predeterminedResponseRealization
      formula := .atom .candidateModelRealizesEPRPredeterminedResponses
      role := .intermediate
      sources :=
        [sectionII
          "the more complete specification is effected by lambda and the predetermined results are represented by A(a,lambda) and B(b,lambda)"
          .directStatement] },
    { id := .localOutcomeDependence
      formula := .atom .eachOutcomeDependsOnlyOnLocalSettingAndHiddenState
      role := .setupPremise
      sources :=
        [sectionII "the vital assumption following eq. (1)" .directStatement] },
    { id := .normalizedDistribution
      formula := .atom .hiddenStateDistributionNormalized
      role := .setupPremise
      sources := [sectionIV "normalization, eq. (12)" .directStatement] },
    { id := .localCorrelationForm
      formula := .atom .correlationHasLocalHiddenVariableFormEq2
      role := .termDefinition
      sources := [sectionII "local hidden-variable correlation, eq. (2)" .directStatement] },
    { id := .singletQuantumCorrelation
      formula := .atom .singletCorrelationEqualsNegativeDotProductEq3
      role := .setupPremise
      sources := [sectionII "quantum singlet expectation, eq. (3)" .directStatement] },
    { id := .statisticalAgreementRequirement
      formula := .atom .completionRetainsQuantumCorrelationPrediction
      role := .setupPremise
      sources :=
        [sectionI "hidden-variable theory reproduces exactly the quantum predictions"
          .directStatement,
         sectionVI "parameters added without changing statistical predictions"
          .directStatement] },
    { id := .singleParticlePureStateGeometry
      formula := .atom .singleParticlePureSpinGeometry
      role := .setupPremise
      sources :=
        [sectionIII
          "pure spin-half state with unit polarization p and a chosen unit measurement direction"
          .directStatement] },
    { id := .singleParticleHemisphereLaw
      formula := .atom .singleParticleUniformHemisphereLaw
      role := .setupPremise
      sources :=
        [sectionIII
          "unit hidden direction lambda uniformly distributed over lambda dot p positive"
          .directStatement] },
    { id := .singleParticleSignResponse
      formula := .atom .singleParticleRotatedSignResponseEq4
      role := .termDefinition
      sources :=
        [sectionIII "sign response for lambda dot a-prime, eq. (4)"
          .directStatement] },
    { id := .singleParticleZeroBoundary
      formula := .atom .singleParticleBoundaryHasZeroWeight
      role := .setupPremise
      sources :=
        [sectionIII
          "zero-dot-product boundary is left unspecified because it has zero probability"
          .directStatement] },
    { id := .singleParticleAverage
      formula := .atom .singleParticleHemisphereAverageEq5
      role := .intermediate
      sources :=
        [sectionIII "hemisphere sign average, eq. (5)" .directStatement] },
    { id := .singleParticleRotationCalibration
      formula := .atom .singleParticleRotationCalibrationEq6
      role := .setupPremise
      sources :=
        [sectionIII "rotate a-prime toward p until eq. (6) holds"
          .directStatement] },
    { id := .singleParticleExpectation
      formula := .atom .singleParticleQuantumExpectationEq7
      role := .intermediate
      sources :=
        [sectionIII "desired spin expectation, eq. (7)" .directStatement] },
    { id := .singleParticleIllustration
      formula :=
        .atom (.hiddenVariableAccountExists .singleSpinMeasurements)
      role := .intermediate
      sources :=
        [sectionIII "single-particle construction, eqs. (4)-(7)"
          .directStatement] },
    { id := .restrictedCorrelationIllustration
      formula :=
        .atom (.hiddenVariableAccountExists .selectedBipartiteCorrelations)
      role := .intermediate
      sources :=
        [sectionIII "local model for the selected properties, eqs. (8)-(10)"
          .directStatement] },
    { id := .isotropicProductMixtureComparison
      formula := .atom .isotropicProductMixtureCorrelationEq11
      role := .intermediate
      sources :=
        [sectionIII "isotropic mixture of opposite-spin product states, eq. (11)"
          .directStatement] },
    { id := .nonlocalCorrelationIllustration
      formula :=
        .atom (.hiddenVariableAccountExists
          .fullSingletCorrelationWithDistantSettingDependence)
      role := .intermediate
      sources :=
        [sectionIII "full correlation reproduced when A and B depend on distant settings"
          .directStatement] },
    { id := .hiddenVariablesNotExcluded
      formula := .atom .hiddenVariablesAloneAreNotExcluded
      role := .interpretation
      sources :=
        [sectionI "hidden-variable interpretation exists but is grossly nonlocal"
          .directStatement,
         sectionIII "three delimiting illustrations" .normalizedStatement] },
    { id := .localityEssential
      formula := .atom .localityIsEssentialDifficulty
      role := .interpretation
      sources :=
        [sectionI "locality creates the essential difficulty" .directStatement,
         sectionIII "distant-setting dependence is what is to be avoided"
          .directStatement] },
    { id := .sameSettingQuantumMinimum
      formula := .atom .sameSettingSingletCorrelationEqualsMinusOne
      role := .intermediate
      sources :=
        [sectionIV "P reaches -1 for equal settings" .directStatement] },
    { id := .outcomeOpposition
      formula := .atom .oppositeOutcomesAlmostEverywhereEq13
      role := .intermediate
      sources :=
        [sectionIV "perfect anticorrelation implies eq. (13)"
          .directStatement] },
    { id := .correlationRewrite
      formula := .atom .correlationRewrittenUsingOneOutcomeFunctionEq14
      role := .intermediate
      sources := [sectionIV "correlation rewrite, eq. (14)" .directStatement] },
    { id := .hiddenAverageLaws
      formula :=
        .atom .singleResponseAverageObeysNormalizedPositiveLinearity
      role := .setupPremise
      sources :=
        [sectionIV "normalized probability average in eqs. (12) and (14)"
          .normalizedStatement,
         sectionIV "absolute-value estimate in the derivation of eq. (15)"
          .normalizedStatement] },
    { id := .bellInequality
      formula :=
        .impl
          (Formula.conjunct
            [ .atom .hiddenStateDistributionNormalized,
              .atom .correlationHasLocalHiddenVariableFormEq2,
              .atom .completionRetainsQuantumCorrelationPrediction ])
          (.atom .bellInequalityEq15)
      role := .intermediate
      sources := [sectionIV "three-setting inequality, eq. (15)" .directStatement] },
    { id := .quantumViolation
      formula := .atom .singletCorrelationViolatesBellInequality
      role := .intermediate
      sources :=
        [sectionIV "eq. (3) cannot satisfy the behavior imposed by eq. (15)"
          .normalizedStatement] },
    { id := .exactIncompatibility
      formula := .neg (.atom .exactLocalHiddenVariableRepresentationExists)
      role := .mainConclusion
      sources :=
        [sectionI "local hidden variables are incompatible with quantum statistics"
          .directStatement,
         sectionIV "exact quantum expectation cannot have form (2)"
          .directStatement] },
    { id := .averagedCorrelationSetup
      formula := .atom .averagedSettingCorrelationsIntroduced
      role := .intermediate
      sources :=
        [sectionIV
          "independent angular averaging of both local and quantum correlations within one selected finite window before eq. (16)"
          .directStatement] },
    { id := .uniformApproximationHypothesis
      formula := .atom .uniformlyAccurateLocalApproximationExists
      role := .setupPremise
      sources :=
        [sectionIV "supposed uniform epsilon bound, eqs. (16)-(18)"
          .normalizedStatement] },
    { id := .averagedApproximationEstimate
      formula := .atom .averagedApproximationEstimateEqs18To21
      role := .intermediate
      sources :=
        [sectionIV
          "transfer the selected uniform epsilon bound to the averages, retain bounded averaged responses, and derive the equal-setting and three-setting estimates, eqs. (18)-(21)"
          .directStatement] },
    { id := .approximationLowerBound
      formula := .atom .approximationErrorLowerBoundEq22
      role := .intermediate
      sources :=
        [sectionIV
          "the chosen directions a dot c = 0 and a dot b = b dot c = 1/sqrt(2) give the explicit eq. (22) bound 4 (epsilon + delta) >= sqrt(2) - 1; positive scales below it exclude a local approximation"
          .directStatement] },
    { id := .arbitraryCloseApproximationImpossible
      formula := .neg (.atom .arbitrarilyCloseLocalApproximationExists)
      role := .intermediate
      sources :=
        [sectionIV "quantum expectation cannot be represented arbitrarily closely"
          .directStatement] },
    { id := .observabilityAssumption
      formula := .atom .everyCompleteHermitianOperatorIsObservable
      role := .setupPremise
      sources :=
        [sectionV "explicit observability assumption, citing Dirac"
          .directStatement] },
    { id := .twoDimensionalSubspaceReduction
      formula :=
        .atom .higherDimensionalSystemsContainAnalogousTwoDimensionalSubspaces
      role := .intermediate
      sources :=
        [sectionV "two-dimensional subspaces and analogous operators"
          .directStatement] },
    { id := .higherDimensionalIncompatibility
      formula :=
        .neg (.atom .separablePredeterminationCompatibleWithAllQuantumStates)
      role := .intermediate
      sources :=
        [sectionV "at least one state is incompatible with separable predetermination"
          .directStatement] },
    { id := .deterministicSupplementCondition
      formula :=
        .impl
          (Formula.conjunct
            [ .atom .outcomeFunctionsTakeValuesPlusOrMinusOne,
              .atom .hiddenStateDistributionNormalized,
              .atom .completionRetainsQuantumCorrelationPrediction ])
          (.atom .deterministicSupplementReproducesQuantumCorrelations)
      role := .setupPremise
      sources :=
        [sectionVI "parameters determine individual results without changing statistics"
          .directStatement] },
    { id := .remoteInfluenceRequired
      formula :=
        .impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
          (.atom .distantSettingCanInfluenceRemoteReading)
      role := .intermediate
      sources :=
        [sectionVI "one device setting must influence the remote reading"
          .directStatement] },
    { id := .instantaneousInfluence
      formula :=
        .impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
          (.atom .influenceMustPropagateInstantaneously)
      role := .intermediate
      sources := [sectionVI "the signal must propagate instantaneously" .directStatement] },
    { id := .lorentzCausalDirectionCriterion
      formula := .atom .lorentzInvariantInfluencePreservesCausalDirection
      role := .setupPremise
      sources :=
        [sectionVI
          "the word 'so' links instantaneous directed signaling to Lorentz failure"
          .reconstructedStep] },
    { id := .lorentzIncompatibility
      formula :=
        .impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
          (.neg (.atom .supplementedTheoryIsLorentzInvariant))
      role := .intermediate
      sources :=
        [sectionVI "such a theory could not be Lorentz invariant"
          .directStatement] },
    { id := .limitedValidityCaveat
      formula := .atom .quantumPredictionsMayHaveLimitedValidity
      role := .interpretation
      sources :=
        [sectionVI "conceivable alternative: quantum predictions have limited validity"
          .directStatement] },
    { id := .fastSettingExperiment
      formula := .atom .fastSettingChangeExperimentIsCrucial
      role := .interpretation
      sources :=
        [sectionVI "settings changed during particle flight test that alternative"
          .directStatement] } ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .specifyExperiment
      premises := []
      conclusion := .experimentSetup
      inference := .introduce
      justification := .definition },
    { id := .statePerfectAnticorrelation
      premises := []
      conclusion := .perfectAnticorrelation
      inference := .introduce
      justification := .importedResult },
    { id := .stateMatchingMeasurementAvailability
      premises := [.experimentSetup]
      conclusion := .matchingMeasurementAvailability
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .stateLocalityHypothesis
      premises := []
      conclusion := .localityHypothesis
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .inferPerfectPredictability
      premises :=
        [.perfectAnticorrelation, .matchingMeasurementAvailability]
      conclusion := .perfectPredictability
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .formulatePredeterminationInference
      premises := []
      conclusion := .predeterminationInference
      inference := .introduce
      justification := .paperDerivation },
    { id := .inferPredeterminedOutcomes
      premises :=
        [.perfectAnticorrelation, .localityHypothesis,
          .perfectPredictability, .predeterminationInference]
      conclusion := .predeterminedOutcomes
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .stateWavefunctionLimitation
      premises := []
      conclusion := .wavefunctionIndividualLimitation
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .inferMoreCompleteSpecification
      premises := [.predeterminedOutcomes, .wavefunctionIndividualLimitation]
      conclusion := .moreCompleteSpecification
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .generalizeHiddenParameter
      premises := []
      conclusion := .hiddenParameterGenerality
      inference := .introduce
      justification := .definition },
    { id := .defineBinaryOutcomeFunctions
      premises := []
      conclusion := .binaryOutcomeFunctions
      inference := .introduce
      justification := .definition },
    { id := .statePredeterminedResponseRealization
      premises := []
      conclusion := .predeterminedResponseRealization
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .encodeLocalOutcomeDependence
      premises :=
        [.predeterminedOutcomes, .localityHypothesis,
          .binaryOutcomeFunctions, .predeterminedResponseRealization]
      conclusion := .localOutcomeDependence
      inference := .reduction
      justification := .paperDerivation },
    { id := .normalizeHiddenDistribution
      premises := []
      conclusion := .normalizedDistribution
      inference := .introduce
      justification := .definition },
    { id := .defineLocalCorrelation
      premises :=
        [.binaryOutcomeFunctions, .localOutcomeDependence,
          .normalizedDistribution]
      conclusion := .localCorrelationForm
      inference := .introduce
      justification := .definition },
    { id := .stateSingletQuantumCorrelation
      premises := []
      conclusion := .singletQuantumCorrelation
      inference := .introduce
      justification := .importedResult },
    { id := .requireStatisticalAgreement
      premises := [.moreCompleteSpecification]
      conclusion := .statisticalAgreementRequirement
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateSingleParticlePureStateGeometry
      premises := []
      conclusion := .singleParticlePureStateGeometry
      inference := .introduce
      justification := .definition },
    { id := .stateSingleParticleHemisphereLaw
      premises := []
      conclusion := .singleParticleHemisphereLaw
      inference := .introduce
      justification := .definition },
    { id := .defineSingleParticleSignResponse
      premises := []
      conclusion := .singleParticleSignResponse
      inference := .introduce
      justification := .definition },
    { id := .recordSingleParticleZeroBoundary
      premises := []
      conclusion := .singleParticleZeroBoundary
      inference := .introduce
      justification := .importedResult },
    { id := .calculateSingleParticleAverage
      premises :=
        [.singleParticleHemisphereLaw, .singleParticleSignResponse,
          .singleParticleZeroBoundary]
      conclusion := .singleParticleAverage
      inference := .computation
      justification := .deferredCalculation },
    { id := .calibrateSingleParticleRotation
      premises := []
      conclusion := .singleParticleRotationCalibration
      inference := .introduce
      justification := .definition },
    { id := .deriveSingleParticleExpectation
      premises :=
        [.singleParticleAverage, .singleParticleRotationCalibration]
      conclusion := .singleParticleExpectation
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .constructSingleParticleModel
      premises :=
        [.singleParticlePureStateGeometry, .singleParticleHemisphereLaw,
          .singleParticleSignResponse, .singleParticleZeroBoundary,
          .singleParticleAverage, .singleParticleRotationCalibration,
          .singleParticleExpectation]
      conclusion := .singleParticleIllustration
      inference := .computation
      justification := .paperDerivation },
    { id := .constructRestrictedCorrelationModel
      premises := [.localCorrelationForm]
      conclusion := .restrictedCorrelationIllustration
      inference := .computation
      justification := .deferredCalculation },
    { id := .calculateIsotropicProductMixture
      premises := []
      conclusion := .isotropicProductMixtureComparison
      inference := .computation
      justification := .paperDerivation },
    { id := .constructNonlocalCorrelationModel
      premises := [.singletQuantumCorrelation]
      conclusion := .nonlocalCorrelationIllustration
      inference := .computation
      justification := .deferredCalculation },
    { id := .delimitHiddenVariableNoGo
      premises :=
        [.singleParticleIllustration, .restrictedCorrelationIllustration,
          .nonlocalCorrelationIllustration]
      conclusion := .hiddenVariablesNotExcluded
      inference := .interpretation
      justification := .interpretiveInference },
    { id := .specializeSameSettingCorrelation
      premises := [.singletQuantumCorrelation]
      conclusion := .sameSettingQuantumMinimum
      inference := .reduction
      justification := .paperDerivation },
    { id := .inferOutcomeOpposition
      premises :=
        [.binaryOutcomeFunctions, .normalizedDistribution,
          .localCorrelationForm, .sameSettingQuantumMinimum,
          .statisticalAgreementRequirement]
      conclusion := .outcomeOpposition
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .rewriteCorrelation
      premises := [.localCorrelationForm, .outcomeOpposition]
      conclusion := .correlationRewrite
      inference := .reduction
      justification := .paperDerivation },
    { id := .stateHiddenAverageLaws
      premises := []
      conclusion := .hiddenAverageLaws
      inference := .introduce
      justification := .importedResult },
    { id := .deriveBellInequality
      premises :=
        [.binaryOutcomeFunctions, .normalizedDistribution,
          .correlationRewrite, .hiddenAverageLaws]
      conclusion := .bellInequality
      inference := .computation
      justification := .paperDerivation },
    { id := .evaluateQuantumViolation
      premises := [.singletQuantumCorrelation, .bellInequality]
      conclusion := .quantumViolation
      inference := .computation
      justification := .deferredCalculation },
    { id := .concludeExactIncompatibility
      premises :=
        [.localCorrelationForm, .statisticalAgreementRequirement,
          .bellInequality, .quantumViolation]
      conclusion := .exactIncompatibility
      inference := .obstruction
      justification := .logicalRule },
    { id := .identifyLocalityAsEssential
      premises :=
        [.nonlocalCorrelationIllustration,
          .hiddenVariablesNotExcluded, .exactIncompatibility]
      conclusion := .localityEssential
      inference := .interpretation
      justification := .interpretiveInference },
    { id := .introduceAveragedCorrelations
      premises := [.localCorrelationForm, .singletQuantumCorrelation]
      conclusion := .averagedCorrelationSetup
      inference := .introduce
      justification := .definition },
    { id := .supposeUniformApproximation
      premises := [.averagedCorrelationSetup]
      conclusion := .uniformApproximationHypothesis
      inference := .introduce
      justification := .reductioHypothesis },
    { id := .deriveAveragedEstimate
      premises :=
        [.binaryOutcomeFunctions, .normalizedDistribution,
          .averagedCorrelationSetup, .uniformApproximationHypothesis]
      conclusion := .averagedApproximationEstimate
      inference := .computation
      justification := .deferredCalculation },
    { id := .deriveApproximationLowerBound
      premises :=
        [.singletQuantumCorrelation, .averagedApproximationEstimate]
      conclusion := .approximationLowerBound
      inference := .computation
      justification := .deferredCalculation },
    { id := .concludeNonapproximability
      premises :=
        [.uniformApproximationHypothesis, .approximationLowerBound]
      conclusion := .arbitraryCloseApproximationImpossible
      inference := .obstruction
      justification := .logicalRule
      discharges := [.supposeUniformApproximation] },
    { id := .stateObservabilityAssumption
      premises := []
      conclusion := .observabilityAssumption
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .reduceToTwoDimensionalSubspaces
      premises := [.observabilityAssumption]
      conclusion := .twoDimensionalSubspaceReduction
      inference := .reduction
      justification := .paperDerivation },
    { id := .generalizeIncompatibility
      premises :=
        [.exactIncompatibility, .twoDimensionalSubspaceReduction]
      conclusion := .higherDimensionalIncompatibility
      inference := .transport
      justification := .paperDerivation },
    { id := .stateDeterministicSupplementCondition
      premises :=
        [.predeterminedOutcomes, .binaryOutcomeFunctions,
          .normalizedDistribution, .statisticalAgreementRequirement]
      conclusion := .deterministicSupplementCondition
      inference := .introduce
      justification := .paperDerivation },
    { id := .inferRemoteInfluence
      premises :=
        [.exactIncompatibility, .deterministicSupplementCondition]
      conclusion := .remoteInfluenceRequired
      inference := .obstruction
      justification := .paperDerivation },
    { id := .inferInstantaneousInfluence
      premises := [.remoteInfluenceRequired, .experimentSetup]
      conclusion := .instantaneousInfluence
      inference := .transport
      justification := .paperDerivation },
    { id := .stateLorentzCausalDirectionCriterion
      premises := []
      conclusion := .lorentzCausalDirectionCriterion
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .inferLorentzIncompatibility
      premises :=
        [.remoteInfluenceRequired, .instantaneousInfluence,
          .lorentzCausalDirectionCriterion]
      conclusion := .lorentzIncompatibility
      inference := .obstruction
      justification := .paperDerivation },
    { id := .recordLimitedValidityCaveat
      premises := []
      conclusion := .limitedValidityCaveat
      inference := .interpretation
      justification := .interpretiveInference },
    { id := .identifyFastSettingExperiment
      premises := [.limitedValidityCaveat]
      conclusion := .fastSettingExperiment
      inference := .interpretation
      justification := .interpretiveInference } ]

def stepSources : StepId → List SourceRef
  | .specifyExperiment =>
      [sectionII "introduce the separated singlet-pair experiment"
        .reconstructedStep]
  | .statePerfectAnticorrelation =>
      [sectionII "use the quantum equal-setting prediction"
        .reconstructedStep]
  | .stateMatchingMeasurementAvailability =>
      [sectionII
        "make the same-component procedure available for any chosen direction"
        .reconstructedStep]
  | .stateLocalityHypothesis =>
      [sectionII "adopt the remote-orientation independence hypothesis"
        .reconstructedStep]
  | .inferPerfectPredictability =>
      [sectionII "predict particle 2 by measuring particle 1"
        .reconstructedStep]
  | .formulatePredeterminationInference =>
      [sectionII "formulate Bell's EPR inference" .reconstructedStep]
  | .inferPredeterminedOutcomes =>
      [sectionII "infer predetermination for any chosen component"
        .reconstructedStep]
  | .stateWavefunctionLimitation =>
      [sectionII "the wavefunction does not fix individual results"
        .reconstructedStep]
  | .inferMoreCompleteSpecification =>
      [sectionII "infer the possibility of a more complete state description"
        .reconstructedStep]
  | .generalizeHiddenParameter =>
      [sectionII "allow lambda to denote arbitrary additional data"
        .reconstructedStep]
  | .defineBinaryOutcomeFunctions =>
      [sectionII "introduce A and B, eq. (1)" .reconstructedStep]
  | .statePredeterminedResponseRealization =>
      [sectionII
        "identify A(a,lambda) and B(b,lambda) with the EPR-predetermined results"
        .reconstructedStep]
  | .encodeLocalOutcomeDependence =>
      [sectionII "encode the vital locality assumption after eq. (1)"
        .reconstructedStep]
  | .normalizeHiddenDistribution =>
      [sectionII "introduce p(lambda) as a probability distribution"
        .reconstructedStep,
       sectionIV "use its normalization, eq. (12)" .reconstructedStep]
  | .defineLocalCorrelation =>
      [sectionII "form the expectation value, eq. (2)" .reconstructedStep]
  | .stateSingletQuantumCorrelation =>
      [sectionII "state the quantum prediction, eq. (3)" .reconstructedStep]
  | .requireStatisticalAgreement =>
      [sectionI "require exact reproduction of quantum statistics"
        .reconstructedStep]
  | .stateSingleParticlePureStateGeometry =>
      [sectionIII "select the pure spin state and measurement geometry"
        .reconstructedStep]
  | .stateSingleParticleHemisphereLaw =>
      [sectionIII "select the uniform polarized-hemisphere hidden law"
        .reconstructedStep]
  | .defineSingleParticleSignResponse =>
      [sectionIII "define the sign response, eq. (4)" .reconstructedStep]
  | .recordSingleParticleZeroBoundary =>
      [sectionIII "retain the zero-probability sign boundary"
        .reconstructedStep]
  | .calculateSingleParticleAverage =>
      [sectionIII "evaluate the hemisphere average, eq. (5)"
        .reconstructedStep]
  | .calibrateSingleParticleRotation =>
      [sectionIII "choose the rotated direction by eq. (6)"
        .reconstructedStep]
  | .deriveSingleParticleExpectation =>
      [sectionIII "combine eqs. (5) and (6) to obtain eq. (7)"
        .reconstructedStep]
  | .constructSingleParticleModel =>
      [sectionIII "construct the single-particle example, eqs. (4)-(7)"
        .reconstructedStep]
  | .constructRestrictedCorrelationModel =>
      [sectionIII "construct the local restricted-correlation example"
        .reconstructedStep]
  | .calculateIsotropicProductMixture =>
      [sectionIII "compute the product-mixture comparison, eq. (11)"
        .reconstructedStep]
  | .constructNonlocalCorrelationModel =>
      [sectionIII "allow distant-setting dependence to recover eq. (3)"
        .reconstructedStep]
  | .delimitHiddenVariableNoGo =>
      [sectionIII "use the illustrations to delimit the no-go result"
        .reconstructedStep]
  | .identifyLocalityAsEssential =>
      [sectionI "identify locality as the essential difficulty"
        .reconstructedStep,
       sectionIII "contrast the nonlocal construction" .reconstructedStep]
  | .specializeSameSettingCorrelation =>
      [sectionIV "specialize eq. (3) to equal settings" .reconstructedStep]
  | .inferOutcomeOpposition =>
      [sectionIV "derive eq. (13) from the minimum correlation"
        .reconstructedStep]
  | .rewriteCorrelation =>
      [sectionIV "substitute eq. (13) into eq. (2) to obtain eq. (14)"
        .reconstructedStep]
  | .stateHiddenAverageLaws =>
      [sectionIV "use normalized positive linear averaging in eqs. (12)-(14)"
        .reconstructedStep]
  | .deriveBellInequality =>
      [sectionIV "checked dichotomic and average algebra culminating in eq. (15)"
        .reconstructedStep]
  | .evaluateQuantumViolation =>
      [sectionIV "compare the local constraint with eq. (3)"
        .reconstructedStep]
  | .concludeExactIncompatibility =>
      [sectionIV "conclude exact incompatibility with form (2)"
        .reconstructedStep]
  | .introduceAveragedCorrelations =>
      [sectionIV
        "average both correlations over one selected finite angular window to ignore isolated failures"
        .reconstructedStep]
  | .supposeUniformApproximation =>
      [sectionIV "suppose the epsilon approximation, eqs. (16)-(18)"
        .reconstructedStep]
  | .deriveAveragedEstimate =>
      [sectionIV
        "derive the transferred averaged epsilon bound, bounded averaged responses, equal-setting estimate, and three-setting estimate in eqs. (18)-(21)"
        .reconstructedStep]
  | .deriveApproximationLowerBound =>
      [sectionIV
        "obtain the explicit eq. (22) inequality 4 (epsilon + delta) >= sqrt(2) - 1 and use positive scales strictly below it to exclude local approximation"
        .reconstructedStep]
  | .concludeNonapproximability =>
      [sectionIV "epsilon cannot be arbitrarily small" .reconstructedStep]
  | .stateObservabilityAssumption =>
      [sectionV "assume complete Hermitian operators are observable"
        .reconstructedStep]
  | .reduceToTwoDimensionalSubspaces =>
      [sectionV "embed the spin argument in two-dimensional subspaces"
        .reconstructedStep]
  | .generalizeIncompatibility =>
      [sectionV "extend incompatibility to at least one state"
        .reconstructedStep]
  | .stateDeterministicSupplementCondition =>
      [sectionVI "state the condition on a supplemented theory"
        .reconstructedStep]
  | .inferRemoteInfluence =>
      [sectionVI "infer influence of one setting on the remote reading"
        .reconstructedStep]
  | .inferInstantaneousInfluence =>
      [sectionVI "infer instantaneous propagation" .reconstructedStep]
  | .stateLorentzCausalDirectionCriterion =>
      [sectionVI
        "make explicit the causal-order premise in the phrase 'so that'"
        .reconstructedStep]
  | .inferLorentzIncompatibility =>
      [sectionVI "infer failure of Lorentz invariance" .reconstructedStep]
  | .recordLimitedValidityCaveat =>
      [sectionVI "retain the conceivable limited-validity alternative"
        .reconstructedStep]
  | .identifyFastSettingExperiment =>
      [sectionVI "identify in-flight setting changes as its test"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | eprFormulation
  | singleParticleConstruction
  | scopeIllustrations
  | exactContradiction
  | robustNonapproximability
  | higherDimensionalGeneralization
  | physicalConclusion
  | limitedValidityAlternative
deriving DecidableEq, Repr

inductive RouteKind where
  | conceptualDerivation
  | constructiveExample
  | delimitingExamples
  | exactNoGo
  | robustNoGo
  | formalExtension
  | conditionalPhysicalConsequence
  | experimentalAlternative
deriving DecidableEq, Repr

def eprFormulationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .eprFormulation
    kind := .conceptualDerivation
    dependsOn := []
    steps :=
      [ .specifyExperiment,
        .statePerfectAnticorrelation,
        .stateMatchingMeasurementAvailability,
        .stateLocalityHypothesis,
        .inferPerfectPredictability,
        .formulatePredeterminationInference,
        .inferPredeterminedOutcomes,
        .stateWavefunctionLimitation,
        .inferMoreCompleteSpecification,
        .generalizeHiddenParameter,
        .defineBinaryOutcomeFunctions,
        .statePredeterminedResponseRealization,
        .encodeLocalOutcomeDependence,
        .normalizeHiddenDistribution,
        .defineLocalCorrelation,
        .stateSingletQuantumCorrelation,
        .requireStatisticalAgreement ]
    outputs :=
      [ .experimentSetup,
        .matchingMeasurementAvailability,
        .localityHypothesis,
        .hiddenParameterGenerality,
        .binaryOutcomeFunctions,
        .normalizedDistribution,
        .predeterminedOutcomes,
        .predeterminedResponseRealization,
        .localOutcomeDependence,
        .localCorrelationForm,
        .singletQuantumCorrelation,
        .statisticalAgreementRequirement ] }

def singleParticleConstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .singleParticleConstruction
    kind := .constructiveExample
    dependsOn := []
    steps :=
      [ .stateSingleParticlePureStateGeometry,
        .stateSingleParticleHemisphereLaw,
        .defineSingleParticleSignResponse,
        .recordSingleParticleZeroBoundary,
        .calculateSingleParticleAverage,
        .calibrateSingleParticleRotation,
        .deriveSingleParticleExpectation,
        .constructSingleParticleModel ]
    outputs :=
      [ .singleParticlePureStateGeometry,
        .singleParticleHemisphereLaw,
        .singleParticleSignResponse,
        .singleParticleZeroBoundary,
        .singleParticleAverage,
        .singleParticleRotationCalibration,
        .singleParticleExpectation,
        .singleParticleIllustration ] }

def scopeIllustrationsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeIllustrations
    kind := .delimitingExamples
    dependsOn := [.exactContradiction, .singleParticleConstruction]
    steps :=
      [ .constructRestrictedCorrelationModel,
        .calculateIsotropicProductMixture,
        .constructNonlocalCorrelationModel,
        .delimitHiddenVariableNoGo,
        .identifyLocalityAsEssential ]
    outputs :=
      [ .restrictedCorrelationIllustration,
        .isotropicProductMixtureComparison,
        .nonlocalCorrelationIllustration,
        .hiddenVariablesNotExcluded,
        .localityEssential ] }

def exactContradictionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactContradiction
    kind := .exactNoGo
    dependsOn := [.eprFormulation]
    steps :=
      [ .specializeSameSettingCorrelation,
        .inferOutcomeOpposition,
        .rewriteCorrelation,
        .stateHiddenAverageLaws,
        .deriveBellInequality,
        .evaluateQuantumViolation,
        .concludeExactIncompatibility ]
    outputs :=
      [ .bellInequality,
        .quantumViolation,
        .exactIncompatibility ] }

def robustNonapproximabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .robustNonapproximability
    kind := .robustNoGo
    dependsOn := [.eprFormulation]
    steps :=
      [ .introduceAveragedCorrelations,
        .supposeUniformApproximation,
        .deriveAveragedEstimate,
        .deriveApproximationLowerBound,
        .concludeNonapproximability ]
    outputs := [.arbitraryCloseApproximationImpossible] }

def higherDimensionalGeneralizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherDimensionalGeneralization
    kind := .formalExtension
    dependsOn := [.exactContradiction]
    steps :=
      [ .stateObservabilityAssumption,
        .reduceToTwoDimensionalSubspaces,
        .generalizeIncompatibility ]
    outputs := [.higherDimensionalIncompatibility] }

def physicalConclusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalConclusion
    kind := .conditionalPhysicalConsequence
    dependsOn := [.exactContradiction]
    steps :=
      [ .stateDeterministicSupplementCondition,
        .inferRemoteInfluence,
        .inferInstantaneousInfluence,
        .stateLorentzCausalDirectionCriterion,
        .inferLorentzIncompatibility ]
    outputs :=
      [ .remoteInfluenceRequired,
        .lorentzIncompatibility ] }

def limitedValidityAlternativeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .limitedValidityAlternative
    kind := .experimentalAlternative
    dependsOn := []
    steps :=
      [ .recordLimitedValidityCaveat,
        .identifyFastSettingExperiment ]
    outputs :=
      [ .limitedValidityCaveat,
        .fastSettingExperiment ] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [ eprFormulationRoute,
    singleParticleConstructionRoute,
    exactContradictionRoute,
    scopeIllustrationsRoute,
    robustNonapproximabilityRoute,
    higherDimensionalGeneralizationRoute,
    physicalConclusionRoute,
    limitedValidityAlternativeRoute ]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Bell's original 1964 local hidden-variable no-go argument"
    sources :=
      [originalPaper "complete original article, §§I-VI, pp. 195-200"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .exactIncompatibility }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    eprFormulationRoute.dependsOn = [] ∧
      singleParticleConstructionRoute.dependsOn = [] ∧
      exactContradictionRoute.dependsOn = [.eprFormulation] ∧
      scopeIllustrationsRoute.dependsOn =
        [.exactContradiction, .singleParticleConstruction] ∧
      robustNonapproximabilityRoute.dependsOn = [.eprFormulation] ∧
      higherDimensionalGeneralizationRoute.dependsOn =
        [.exactContradiction] ∧
      physicalConclusionRoute.dependsOn = [.exactContradiction] ∧
      limitedValidityAlternativeRoute.dependsOn = [] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .specifyExperiment =
        some ([], .experimentSetup) ∧
      argument.stepRule? .statePerfectAnticorrelation =
        some ([], .perfectAnticorrelation) ∧
      argument.stepRule? .stateLocalityHypothesis =
        some ([], .localityHypothesis) ∧
      argument.stepRule? .formulatePredeterminationInference =
        some ([], .predeterminationInference) ∧
      argument.stepRule? .stateWavefunctionLimitation =
        some ([], .wavefunctionIndividualLimitation) ∧
      argument.stepRule? .generalizeHiddenParameter =
        some ([], .hiddenParameterGenerality) ∧
      argument.stepRule? .defineBinaryOutcomeFunctions =
        some ([], .binaryOutcomeFunctions) ∧
      argument.stepRule? .statePredeterminedResponseRealization =
        some ([], .predeterminedResponseRealization) ∧
      argument.stepRule? .normalizeHiddenDistribution =
        some ([], .normalizedDistribution) ∧
      argument.stepRule? .stateSingletQuantumCorrelation =
        some ([], .singletQuantumCorrelation) ∧
      argument.stepRule? .stateSingleParticlePureStateGeometry =
        some ([], .singleParticlePureStateGeometry) ∧
      argument.stepRule? .stateSingleParticleHemisphereLaw =
        some ([], .singleParticleHemisphereLaw) ∧
      argument.stepRule? .defineSingleParticleSignResponse =
        some ([], .singleParticleSignResponse) ∧
      argument.stepRule? .recordSingleParticleZeroBoundary =
        some ([], .singleParticleZeroBoundary) ∧
      argument.stepRule? .calibrateSingleParticleRotation =
        some ([], .singleParticleRotationCalibration) ∧
      argument.stepRule? .stateHiddenAverageLaws =
        some ([], .hiddenAverageLaws) ∧
      argument.stepRule? .stateObservabilityAssumption =
        some ([], .observabilityAssumption) ∧
      argument.stepRule? .stateLorentzCausalDirectionCriterion =
        some ([], .lorentzCausalDirectionCriterion) ∧
      argument.stepRule? .recordLimitedValidityCaveat =
        some ([], .limitedValidityCaveat) := by
  repeat' constructor

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .stateMatchingMeasurementAvailability =
        some ([.experimentSetup], .matchingMeasurementAvailability) ∧
      argument.stepRule? .inferPerfectPredictability =
        some ([.perfectAnticorrelation, .matchingMeasurementAvailability],
          .perfectPredictability) ∧
      argument.stepRule? .inferPredeterminedOutcomes =
        some ([.perfectAnticorrelation, .localityHypothesis,
          .perfectPredictability, .predeterminationInference],
          .predeterminedOutcomes) ∧
      argument.stepRule? .inferMoreCompleteSpecification =
        some ([.predeterminedOutcomes, .wavefunctionIndividualLimitation],
          .moreCompleteSpecification) ∧
      argument.stepRule? .encodeLocalOutcomeDependence =
        some ([.predeterminedOutcomes, .localityHypothesis,
          .binaryOutcomeFunctions, .predeterminedResponseRealization],
          .localOutcomeDependence) ∧
      argument.stepRule? .defineLocalCorrelation =
        some ([.binaryOutcomeFunctions, .localOutcomeDependence,
          .normalizedDistribution], .localCorrelationForm) ∧
      argument.stepRule? .requireStatisticalAgreement =
        some ([.moreCompleteSpecification],
          .statisticalAgreementRequirement) ∧
      argument.stepRule? .calculateSingleParticleAverage =
        some ([.singleParticleHemisphereLaw, .singleParticleSignResponse,
          .singleParticleZeroBoundary], .singleParticleAverage) ∧
      argument.stepRule? .deriveSingleParticleExpectation =
        some ([.singleParticleAverage, .singleParticleRotationCalibration],
          .singleParticleExpectation) ∧
      argument.stepRule? .constructSingleParticleModel =
        some ([.singleParticlePureStateGeometry,
          .singleParticleHemisphereLaw, .singleParticleSignResponse,
          .singleParticleZeroBoundary, .singleParticleAverage,
          .singleParticleRotationCalibration, .singleParticleExpectation],
          .singleParticleIllustration) ∧
      argument.stepRule? .constructRestrictedCorrelationModel =
        some ([.localCorrelationForm], .restrictedCorrelationIllustration) ∧
      argument.stepRule? .constructNonlocalCorrelationModel =
        some ([.singletQuantumCorrelation], .nonlocalCorrelationIllustration) ∧
      argument.stepRule? .delimitHiddenVariableNoGo =
        some ([.singleParticleIllustration,
          .restrictedCorrelationIllustration,
          .nonlocalCorrelationIllustration], .hiddenVariablesNotExcluded) ∧
      argument.stepRule? .specializeSameSettingCorrelation =
        some ([.singletQuantumCorrelation], .sameSettingQuantumMinimum) ∧
      argument.stepRule? .inferOutcomeOpposition =
        some ([.binaryOutcomeFunctions, .normalizedDistribution,
          .localCorrelationForm, .sameSettingQuantumMinimum,
          .statisticalAgreementRequirement], .outcomeOpposition) ∧
      argument.stepRule? .rewriteCorrelation =
        some ([.localCorrelationForm, .outcomeOpposition],
          .correlationRewrite) ∧
      argument.stepRule? .deriveBellInequality =
        some ([.binaryOutcomeFunctions, .normalizedDistribution,
          .correlationRewrite, .hiddenAverageLaws], .bellInequality) ∧
      argument.stepRule? .evaluateQuantumViolation =
        some ([.singletQuantumCorrelation, .bellInequality],
          .quantumViolation) ∧
      argument.stepRule? .concludeExactIncompatibility =
        some ([.localCorrelationForm, .statisticalAgreementRequirement,
          .bellInequality, .quantumViolation], .exactIncompatibility) ∧
      argument.stepRule? .identifyLocalityAsEssential =
        some ([.nonlocalCorrelationIllustration,
          .hiddenVariablesNotExcluded, .exactIncompatibility],
          .localityEssential) ∧
      argument.stepRule? .introduceAveragedCorrelations =
        some ([.localCorrelationForm, .singletQuantumCorrelation],
          .averagedCorrelationSetup) ∧
      argument.stepRule? .supposeUniformApproximation =
        some ([.averagedCorrelationSetup], .uniformApproximationHypothesis) ∧
      argument.stepRule? .deriveAveragedEstimate =
        some ([.binaryOutcomeFunctions, .normalizedDistribution,
          .averagedCorrelationSetup, .uniformApproximationHypothesis],
          .averagedApproximationEstimate) ∧
      argument.stepRule? .deriveApproximationLowerBound =
        some ([.singletQuantumCorrelation, .averagedApproximationEstimate],
          .approximationLowerBound) ∧
      argument.stepRule? .concludeNonapproximability =
        some ([.uniformApproximationHypothesis, .approximationLowerBound],
          .arbitraryCloseApproximationImpossible) ∧
      argument.stepRule? .reduceToTwoDimensionalSubspaces =
        some ([.observabilityAssumption], .twoDimensionalSubspaceReduction) ∧
      argument.stepRule? .generalizeIncompatibility =
        some ([.exactIncompatibility, .twoDimensionalSubspaceReduction],
          .higherDimensionalIncompatibility) ∧
      argument.stepRule? .stateDeterministicSupplementCondition =
        some ([.predeterminedOutcomes, .binaryOutcomeFunctions,
          .normalizedDistribution, .statisticalAgreementRequirement],
          .deterministicSupplementCondition) ∧
      argument.stepRule? .inferRemoteInfluence =
        some ([.exactIncompatibility, .deterministicSupplementCondition],
          .remoteInfluenceRequired) ∧
      argument.stepRule? .inferInstantaneousInfluence =
        some ([.remoteInfluenceRequired, .experimentSetup],
          .instantaneousInfluence) ∧
      argument.stepRule? .inferLorentzIncompatibility =
        some ([.remoteInfluenceRequired, .instantaneousInfluence,
          .lorentzCausalDirectionCriterion], .lorentzIncompatibility) ∧
      argument.stepRule? .identifyFastSettingExperiment =
        some ([.limitedValidityCaveat], .fastSettingExperiment) := by
  repeat' constructor

private def exact_route_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .specializeSameSettingCorrelation =
      some ([.singletQuantumCorrelation], .sameSettingQuantumMinimum) ∧
    argument.stepRule? .inferOutcomeOpposition =
      some ([.binaryOutcomeFunctions, .normalizedDistribution,
        .localCorrelationForm, .sameSettingQuantumMinimum,
        .statisticalAgreementRequirement], .outcomeOpposition) ∧
    argument.stepRule? .rewriteCorrelation =
      some ([.localCorrelationForm, .outcomeOpposition],
        .correlationRewrite) ∧
    argument.stepRule? .deriveBellInequality =
      some ([.binaryOutcomeFunctions, .normalizedDistribution,
        .correlationRewrite, .hiddenAverageLaws], .bellInequality) ∧
    argument.stepRule? .evaluateQuantumViolation =
      some ([.singletQuantumCorrelation, .bellInequality],
        .quantumViolation) ∧
    argument.stepRule? .concludeExactIncompatibility =
      some ([.localCorrelationForm, .statisticalAgreementRequirement,
        .bellInequality, .quantumViolation], .exactIncompatibility)

private def scope_route_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .constructRestrictedCorrelationModel =
      some ([.localCorrelationForm], .restrictedCorrelationIllustration) ∧
    argument.stepRule? .constructNonlocalCorrelationModel =
      some ([.singletQuantumCorrelation], .nonlocalCorrelationIllustration) ∧
    argument.stepRule? .delimitHiddenVariableNoGo =
      some ([.singleParticleIllustration, .restrictedCorrelationIllustration,
        .nonlocalCorrelationIllustration], .hiddenVariablesNotExcluded) ∧
    argument.stepRule? .identifyLocalityAsEssential =
      some ([.nonlocalCorrelationIllustration,
        .hiddenVariablesNotExcluded, .exactIncompatibility],
        .localityEssential)

private def robust_and_higher_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .introduceAveragedCorrelations =
      some ([.localCorrelationForm, .singletQuantumCorrelation],
        .averagedCorrelationSetup) ∧
    argument.stepRule? .deriveAveragedEstimate =
      some ([.binaryOutcomeFunctions, .normalizedDistribution,
        .averagedCorrelationSetup, .uniformApproximationHypothesis],
        .averagedApproximationEstimate) ∧
    argument.stepRule? .deriveApproximationLowerBound =
      some ([.singletQuantumCorrelation, .averagedApproximationEstimate],
        .approximationLowerBound) ∧
    argument.stepRule? .generalizeIncompatibility =
      some ([.exactIncompatibility, .twoDimensionalSubspaceReduction],
        .higherDimensionalIncompatibility)

private def physical_route_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .stateDeterministicSupplementCondition =
      some ([.predeterminedOutcomes, .binaryOutcomeFunctions,
        .normalizedDistribution, .statisticalAgreementRequirement],
        .deterministicSupplementCondition) ∧
    argument.stepRule? .inferRemoteInfluence =
      some ([.exactIncompatibility, .deterministicSupplementCondition],
        .remoteInfluenceRequired) ∧
    argument.stepRule? .inferInstantaneousInfluence =
      some ([.remoteInfluenceRequired, .experimentSetup],
        .instantaneousInfluence)

def dependent_step_rules_name_inherited_outputs : Prop :=
  exact_route_step_rules_name_inherited_outputs ∧
    scope_route_step_rules_name_inherited_outputs ∧
      robust_and_higher_step_rules_name_inherited_outputs ∧
        physical_route_step_rules_name_inherited_outputs

theorem dependent_steps_name_inherited_outputs :
    dependent_step_rules_name_inherited_outputs := by
  unfold dependent_step_rules_name_inherited_outputs
  constructor
  · unfold exact_route_step_rules_name_inherited_outputs
    native_decide
  constructor
  · unfold scope_route_step_rules_name_inherited_outputs
    native_decide
  constructor
  · unfold robust_and_higher_step_rules_name_inherited_outputs
    native_decide
  · unfold physical_route_step_rules_name_inherited_outputs
    native_decide

def dependent_routes_consume_certified_predecessor_outputs_property : Prop :=
  argument.ClaimReliesOnStep
      .exactIncompatibility .stateSingletQuantumCorrelation ∧
    argument.ClaimReliesOnStep
      .exactIncompatibility .requireStatisticalAgreement ∧
    argument.ClaimReliesOnStep
      .localityEssential .constructSingleParticleModel ∧
    argument.ClaimReliesOnStep
      .localityEssential .concludeExactIncompatibility ∧
    argument.ClaimReliesOnStep
      .arbitraryCloseApproximationImpossible .defineLocalCorrelation ∧
    argument.ClaimReliesOnStep
      .arbitraryCloseApproximationImpossible .stateSingletQuantumCorrelation ∧
    argument.ClaimReliesOnStep
      .higherDimensionalIncompatibility .concludeExactIncompatibility ∧
    argument.ClaimReliesOnStep
      .lorentzIncompatibility .concludeExactIncompatibility ∧
    argument.ClaimReliesOnStep
      .lorentzIncompatibility .specifyExperiment ∧
    argument.ClaimReliesOnStep
      .lorentzIncompatibility .requireStatisticalAgreement

theorem dependent_routes_consume_certified_predecessor_outputs :
    dependent_routes_consume_certified_predecessor_outputs_property := by
  unfold dependent_routes_consume_certified_predecessor_outputs_property
  native_decide

/--
Bell's final paragraph offers limited validity as a conceivable alternative
to the preceding conditional conclusion.  It is not licensed by failure of
Lorentz invariance, and the fast-setting proposal belongs to the same
independent experimental route.
-/
theorem limited_validity_alternative_is_not_a_lorentz_consequence :
    physicalConclusionRoute.outputs =
        [.remoteInfluenceRequired, .lorentzIncompatibility] ∧
      limitedValidityAlternativeRoute.outputs =
        [.limitedValidityCaveat, .fastSettingExperiment] ∧
      argument.stepRule? .recordLimitedValidityCaveat =
        some ([], .limitedValidityCaveat) ∧
      argument.ClaimIndependentOfStep
        .limitedValidityCaveat .inferLorentzIncompatibility ∧
      argument.ClaimIndependentOfStep
        .fastSettingExperiment .inferLorentzIncompatibility := by
  native_decide

theorem robust_reductio_is_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by
  rfl

theorem robust_reductio_is_discharged_from_route_output :
    argument.ClaimIndependentOfJustification
      .arbitraryCloseApproximationImpossible .reductioHypothesis := by
  rfl

theorem exact_bell_inequality_is_independent_of_deferred_calculation :
    argument.ClaimIndependentOfJustification
      .bellInequality .deferredCalculation := by
  rfl

theorem local_response_dependence_uses_epr_predetermination_and_model_realization :
    argument.ClaimReliesOnStep
        .localOutcomeDependence .inferPredeterminedOutcomes ∧
      argument.ClaimReliesOnStep
        .localOutcomeDependence .statePredeterminedResponseRealization := by
  decide

theorem perfect_predictability_depends_on_matching_measurement_availability :
    argument.ClaimReliesOnStep
      .perfectPredictability .stateMatchingMeasurementAvailability := by
  decide

theorem probability_normalization_is_not_inferred_from_hidden_parameter_generality :
    argument.ClaimIndependentOfStep
      .normalizedDistribution .generalizeHiddenParameter := by
  decide

theorem single_particle_expectation_uses_average_and_rotation_calibration :
    argument.ClaimReliesOnStep
        .singleParticleExpectation .calculateSingleParticleAverage ∧
      argument.ClaimReliesOnStep
        .singleParticleExpectation .calibrateSingleParticleRotation := by
  decide

theorem single_particle_account_retains_source_construction :
    argument.ClaimReliesOnStep
        .singleParticleIllustration .stateSingleParticlePureStateGeometry ∧
      argument.ClaimReliesOnStep
        .singleParticleIllustration .stateSingleParticleHemisphereLaw ∧
      argument.ClaimReliesOnStep
        .singleParticleIllustration .defineSingleParticleSignResponse ∧
      argument.ClaimReliesOnStep
        .singleParticleIllustration .recordSingleParticleZeroBoundary ∧
      argument.ClaimReliesOnStep
        .singleParticleIllustration .calculateSingleParticleAverage ∧
      argument.ClaimReliesOnStep
        .singleParticleIllustration .calibrateSingleParticleRotation ∧
      argument.ClaimReliesOnStep
        .singleParticleIllustration .deriveSingleParticleExpectation := by
  decide

theorem instantaneous_conclusion_depends_on_experiment_setup :
    argument.ClaimReliesOnStep
      .instantaneousInfluence .specifyExperiment := by
  decide

theorem lorentz_conclusion_depends_on_experiment_setup :
    argument.ClaimReliesOnStep
      .lorentzIncompatibility .specifyExperiment := by
  decide

theorem lorentz_conclusion_depends_on_causal_direction_criterion :
    argument.ClaimReliesOnStep
      .lorentzIncompatibility .stateLorentzCausalDirectionCriterion := by
  decide

end PhysicsLogic.Papers.Bell1964
