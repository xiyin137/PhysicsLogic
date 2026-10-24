import PhysicsLogic.Logic.Route

/-!
# Stanley 1968 Source Map

This auxiliary module records paper order, provenance, and epistemic status
for Stanley's infinite-spin-dimensionality argument.  The physical semantics
are in `PhysicsLogic.Papers.Stanley1968`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Stanley1968

open PhysicsLogic.Logic

inductive Atom where
  | modelDefinitions
  | spinFamilyVaries
  | noncriticalTemperatureSetup
  | sharedLargeParameterSetup
  | normalizedPartitionSetup
  | constraintIntegralCalculation
  | constraintIntegralResult
  | stationaryPointCalculation
  | stationaryPointResult
  | normalizationCalculation
  | normalizationResult
  | remainderCalculation
  | vanishingRemainder
  | sharedAsymptoticOrganization
  | freeEnergyLimitIdentification
  | establishedSphericalFreeEnergyLimit
  | completeFreeEnergyDerivation
  | highTemperatureCalculation
  | tenTermAgreement
  | linearChainSetup
  | besselAsymptotic
  | linearChainCalculation
  | exactLinearChainLimit
  | mSphericalTheorem
  | inverseSiteEnergyCalculation
  | inverseSiteEnergyChange
  | continuationAssessment
  | continuationExpectation
  | utilityAssessment
  | utilityAnchor
  | approximationTest
  | heisenbergApproximationExpectation
  | finiteDimensionControlOpen
  | criticalScopeAssessment
  | criticalOrderCommutationOpen
  | criticalIndexAgreementOpen
  | discontinuityNotRuledOut
  | criticalScopeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | definitions
  | familyVariation
  | temperatureSetup
  | sharedSetup
  | partitionSetup
  | constraintCalculation
  | constraintResult
  | stationaryCalculation
  | stationaryResult
  | normalizationCalculation
  | normalizationResult
  | remainderCalculation
  | remainderResult
  | asymptoticOrganization
  | limitIdentification
  | establishedLimit
  | completeDerivation
  | highTemperatureCalculation
  | highTemperatureAgreement
  | chainSetup
  | besselAsymptotic
  | chainCalculation
  | chainLimit
  | mSphericalTheorem
  | inverseSiteEnergyCalculation
  | inverseSiteEnergy
  | continuationAssessment
  | continuationExpectation
  | utilityAssessment
  | utilityAnchor
  | approximationTest
  | heisenbergExpectation
  | finiteControlScope
  | criticalScopeAssessment
  | criticalOrderScope
  | criticalAgreementScope
  | discontinuityScope
  | criticalResult
deriving DecidableEq, Repr

inductive StepId where
  | stateModelDefinitions
  | stateFamilyVariation
  | stateNoncriticalTemperature
  | realizeSharedSetup
  | stateNormalizedPartition
  | supplyConstraintCalculation
  | deriveConstraintResult
  | supplyStationaryCalculation
  | deriveStationaryResult
  | supplyNormalizationCalculation
  | deriveNormalizationResult
  | supplyRemainderCalculation
  | deriveVanishingRemainder
  | realizeAsymptoticOrganization
  | supplyLimitIdentification
  | establishSphericalLimit
  | retainCompleteDerivation
  | supplyHighTemperatureCalculation
  | deriveTenTermAgreement
  | stateLinearChainSetup
  | supplyBesselAsymptotic
  | supplyLinearChainCalculation
  | deriveExactLinearChainLimit
  | importMSphericalTheorem
  | supplyInverseSiteEnergyCalculation
  | calculateInverseSiteEnergy
  | supplyContinuationAssessment
  | retainContinuationExpectation
  | stateUtilityAssessment
  | stateUtilityAnchor
  | stateApproximationTest
  | retainHeisenbergExpectation
  | retainFiniteControlScope
  | stateCriticalScopeAssessment
  | retainCriticalOrderScope
  | retainCriticalAgreementScope
  | retainDiscontinuityScope
  | deriveCriticalScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | modelFamilySetup
  | normalizedPartitionFreeEnergy
  | highTemperatureSupport
  | exactLinearChainCheck
  | mSphericalHeuristic
  | proposedUses
  | criticalIndexScope
deriving DecidableEq, Repr

inductive RouteKind where
  | physicalDefinitions
  | paperDerivation
  | finiteOrderSupport
  | exactSpecialCase
  | importedTheoremHeuristic
  | authorProposal
  | openOrderOfLimitsObligation
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "H. E. Stanley, Spherical Model as the Limit of Infinite Spin Dimensionality, Physical Review 176 (1968) 718-722"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review p. " ++ toString number ++ ": " ++ description)
    relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review " ++ pages ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .definitions .modelDefinitions .termDefinition
      [pageRange "pp. 718-720, eqs. (1a)-(3) and (22)"
        "define the spherical model, the locally constrained nu-component spin family, and finite lattice size N before the joint nu,N limit; equation (1b) retains the single global sum_i sigma_i^2=N, while equation (2b) retains sum_alpha S_(i alpha)^2=nu separately at every site"],
    paperClaim .familyVariation .spinFamilyVaries .setupPremise
      [page 718 "nu labels distinct one-, two-, three-, and infinite-component spin descriptions"],
    paperClaim .temperatureSetup .noncriticalTemperatureSetup .setupPremise
      [pageRange "pp. 718 and 721-722"
        "the free-energy argument is scoped away from the critical temperature"],
    paperClaim .sharedSetup .sharedLargeParameterSetup .intermediate
      [pageRange "pp. 718-722"
        "reconstruct the varying family and noncritical free-energy sector as a large-parameter setup"
        .reconstructedStep],
    paperClaim .partitionSetup .normalizedPartitionSetup .setupPremise
      [pageRange "pp. 718-719, eqs. (3)-(6)"
        "define the normalized partition function and represent every local spin constraint by an auxiliary integral"],
    paperClaim .constraintCalculation .constraintIntegralCalculation
      .intermediate
      [pageRange "pp. 719-720, eqs. (7)-(11)"
        "interchange integrations, factor the Cartesian components, and obtain the exponent F"
        .reconstructedStep],
    paperClaim .constraintResult .constraintIntegralResult .intermediate
      [page 719 "equations (7)-(11) give the factorized auxiliary-integral representation"],
    paperClaim .stationaryCalculation .stationaryPointCalculation
      .intermediate
      [pageRange "pp. 719-720, eqs. (12)-(20)"
        "solve the stationarity conditions and expand about the common stationary point"
        .reconstructedStep],
    paperClaim .stationaryResult .stationaryPointResult .intermediate
      [page 719 "equations (13)-(18) identify the vector-model and spherical-model stationary equations"],
    paperClaim .normalizationCalculation .normalizationCalculation
      .intermediate
      [page 720 "equations (21)-(25) calculate the zero-coupling normalization and normalized logarithm"
        .reconstructedStep],
    paperClaim .normalizationResult .normalizationResult .intermediate
      [page 720 "equations (22)-(25) give the normalized free-energy expression before the equation-(24) remainder is removed"],
    paperClaim .remainderCalculation .remainderCalculation .intermediate
      [page 720 "the final fluctuation term in equation (24) is shown to vanish"
        .reconstructedStep],
    paperClaim .remainderResult .vanishingRemainder .intermediate
      [page 720 "the last term on the right of equation (24) is zero in the joint limit: log R/(nu N) tends to zero for independently growing spin dimension and admissible site cardinality; the positive real fluctuation factor is the output of the contour calculation, not an arbitrary zero-valued readout"],
    paperClaim .asymptoticOrganization .sharedAsymptoticOrganization
      .intermediate
      [page 720
        "the varying spin family has an actual aggregate nonleading remainder that is suppressed in the selected noncritical free-energy sector"
        .reconstructedStep],
    paperClaim .limitIdentification .freeEnergyLimitIdentification
      .intermediate
      [page 720 "retain equation (24)'s beta/free-energy, log(2K), stationary, and normalized-log-remainder accounting, then use equations (25)-(27) to identify the limit with Berlin-Kac equation (C11); the recorded remainder value must be the actual joint limit, so its zero value follows by limit uniqueness"
        .reconstructedStep],
    paperClaim .establishedLimit .establishedSphericalFreeEnergyLimit
      .mainConclusion
      [pageRange "pp. 718 and 720, abstract and eq. (27)"
        "the vector-spin free energy approaches the spherical-model free energy as spin dimensionality tends to infinity, retaining equation (24)'s accounting"],
    paperClaim .completeDerivation .completeFreeEnergyDerivation
      .mainConclusion
      [pageRange "pp. 718-720, eqs. (1)-(27)"
        "retain the complete normalized-partition, saddle-point, normalization, equation-(24) accounting, remainder, and limit route"
        .reconstructedStep],
    paperClaim .highTemperatureCalculation .highTemperatureCalculation
      .intermediate
      [pageRange "pp. 720-721, discussion item (a)"
        "calculate the first ten high-temperature terms"
        .reconstructedStep],
    paperClaim .highTemperatureAgreement .tenTermAgreement .evidence
      [pageRange "pp. 720-721"
        "the first ten susceptibility and free-energy terms agree in the infinite-component limit"],
    paperClaim .chainSetup .linearChainSetup .setupPremise
      [page 720 "discussion item (b) selects the one-dimensional linear chain"],
    paperClaim .besselAsymptotic .besselAsymptotic .intermediate
      [page 720
        "equations (28)-(29) use the large-order modified-Bessel asymptotic with the finite-spin Gamma/Bessel factors and the limiting square-root/log terms retained"],
    paperClaim .chainCalculation .linearChainCalculation .intermediate
      [page 720 "calculate the exact arbitrary-nu chain free energy and take nu to infinity"
        .reconstructedStep],
    paperClaim .chainLimit .exactLinearChainLimit .evidence
      [page 720
        "equation (29)'s explicit limiting free-energy formula agrees rigorously with Berlin-Kac equation (C18) for the one-dimensional chain"],
    paperClaim .mSphericalTheorem .mSphericalTheorem .setupPremise
      [page 721 "import the theorem equating m-spherical thermodynamic functions with the ordinary spherical model"],
    paperClaim .inverseSiteEnergyCalculation .inverseSiteEnergyCalculation
      .intermediate
      [page 721
        "supply the inverse-site-order energy-change calculation contract"
        .reconstructedStep],
    paperClaim .inverseSiteEnergy .inverseSiteEnergyChange .intermediate
      [page 721 "breaking the dashed auxiliary couplings changes the nearest-neighbor energy by order 1/N"],
    paperClaim .continuationAssessment .continuationAssessment .intermediate
      [page 721
        "supply the qualified continuation-from-theorem-and-energy assessment"
        .reconstructedStep],
    paperClaim .continuationExpectation .continuationExpectation
      .mainConclusion
      [page 721 "the paper says one might expect the m-spherical theorem to continue to hold"],
    paperClaim .utilityAssessment .utilityAssessment .setupPremise
      [page 721
        "state the anchor, approximation-test, Heisenberg expectation, and finite-control scope together"],
    paperClaim .utilityAnchor .utilityAnchor .intermediate
      [page 721 "the infinite-component solution is proposed as an exact anchor point"],
    paperClaim .approximationTest .approximationTest .intermediate
      [page 721 "approximation techniques can be tested against exact spherical-model critical properties"],
    paperClaim .heisenbergExpectation .heisenbergApproximationExpectation
      .mainConclusion
      [page 721 "a large-nu expansion might approximate the three-component Heisenberg model"],
    paperClaim .finiteControlScope .finiteDimensionControlOpen
      .mainConclusion
      [page 721 "finite-dimensional two- and three-dimensional problems remain unsolved"],
    paperClaim .criticalScopeAssessment .criticalScopeAssessment
      .setupPremise
      [pageRange "pp. 721-722, eqs. (A1)-(A3)"
        "state the critical-temperature setup and the three open appendix obligations"],
    paperClaim .criticalOrderScope .criticalOrderCommutationOpen
      .intermediate
      [pageRange "pp. 721-722, eqs. (A1)-(A3)"
        "the free-energy proof away from Tc does not establish interchange of the nu and T-to-Tc limits"],
    paperClaim .criticalAgreementScope .criticalIndexAgreementOpen
      .intermediate
      [pageRange "pp. 721-722, eq. (A2)"
        "equality of critical indices is not established"],
    paperClaim .discontinuityScope .discontinuityNotRuledOut
      .intermediate
      [page 722 "finite high-temperature evidence does not rule out discontinuous critical-index behavior"],
    paperClaim .criticalResult .criticalScopeResult .mainConclusion
      [pageRange "pp. 721-722, Appendix"
        "at the selected critical temperature, retain the noncritical free-energy limit while withholding critical-index equality and continuity"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateModelDefinitions, premises := [], conclusion := .definitions,
      inference := .introduce, justification := .definition },
    { id := .stateFamilyVariation, premises := [], conclusion := .familyVariation,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateNoncriticalTemperature, premises := [],
      conclusion := .temperatureSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .realizeSharedSetup,
      premises := [.familyVariation, .temperatureSetup],
      conclusion := .sharedSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .stateNormalizedPartition, premises := [],
      conclusion := .partitionSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyConstraintCalculation,
      premises := [],
      conclusion := .constraintCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConstraintResult,
      premises := [.definitions, .partitionSetup, .constraintCalculation],
      conclusion := .constraintResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyStationaryCalculation, premises := [],
      conclusion := .stationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStationaryResult,
      premises := [.constraintResult, .stationaryCalculation],
      conclusion := .stationaryResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyNormalizationCalculation, premises := [],
      conclusion := .normalizationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNormalizationResult,
      premises := [.partitionSetup, .normalizationCalculation],
      conclusion := .normalizationResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyRemainderCalculation, premises := [],
      conclusion := .remainderCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVanishingRemainder,
      premises := [.stationaryResult, .remainderCalculation],
      conclusion := .remainderResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeAsymptoticOrganization,
      premises := [.familyVariation, .temperatureSetup, .remainderResult],
      conclusion := .asymptoticOrganization,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .supplyLimitIdentification,
      premises := [],
      conclusion := .limitIdentification, inference := .transport,
      justification := .paperDerivation },
    { id := .establishSphericalLimit,
      premises := [.sharedSetup, .asymptoticOrganization,
        .constraintResult, .stationaryResult, .normalizationResult,
        .remainderResult, .limitIdentification],
      conclusion := .establishedLimit, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainCompleteDerivation,
      premises := [.constraintResult, .stationaryResult,
        .normalizationResult, .remainderResult, .establishedLimit],
      conclusion := .completeDerivation, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyHighTemperatureCalculation, premises := [],
      conclusion := .highTemperatureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTenTermAgreement,
      premises := [.definitions, .highTemperatureCalculation],
      conclusion := .highTemperatureAgreement,
      inference := .evidentialSupport, justification := .paperDerivation },
    { id := .stateLinearChainSetup, premises := [], conclusion := .chainSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyBesselAsymptotic, premises := [],
      conclusion := .besselAsymptotic, inference := .computation,
      justification := .importedResult },
    { id := .supplyLinearChainCalculation,
      premises := [],
      conclusion := .chainCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExactLinearChainLimit,
      premises := [.chainSetup, .besselAsymptotic, .chainCalculation],
      conclusion := .chainLimit, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .importMSphericalTheorem, premises := [],
      conclusion := .mSphericalTheorem, inference := .introduce,
      justification := .importedResult },
    { id := .supplyInverseSiteEnergyCalculation, premises := [],
      conclusion := .inverseSiteEnergyCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .calculateInverseSiteEnergy,
      premises := [.mSphericalTheorem, .inverseSiteEnergyCalculation],
      conclusion := .inverseSiteEnergy, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyContinuationAssessment, premises := [],
      conclusion := .continuationAssessment,
      inference := .logicalComposition, justification := .authorExpectation },
    { id := .retainContinuationExpectation,
      premises := [.mSphericalTheorem, .inverseSiteEnergy,
        .continuationAssessment],
      conclusion := .continuationExpectation, inference := .approximation,
      justification := .authorExpectation },
    { id := .stateUtilityAssessment, premises := [],
      conclusion := .utilityAssessment, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateUtilityAnchor, premises := [.utilityAssessment],
      conclusion := .utilityAnchor,
      inference := .introduce, justification := .interpretiveInference },
    { id := .stateApproximationTest, premises := [.utilityAssessment],
      conclusion := .approximationTest, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainHeisenbergExpectation,
      premises := [.utilityAssessment],
      conclusion := .heisenbergExpectation, inference := .approximation,
      justification := .authorExpectation },
    { id := .retainFiniteControlScope, premises := [.utilityAssessment],
      conclusion := .finiteControlScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .stateCriticalScopeAssessment, premises := [],
      conclusion := .criticalScopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainCriticalOrderScope,
      premises := [.criticalScopeAssessment],
      conclusion := .criticalOrderScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .retainCriticalAgreementScope,
      premises := [.criticalScopeAssessment],
      conclusion := .criticalAgreementScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .retainDiscontinuityScope,
      premises := [.criticalScopeAssessment],
      conclusion := .discontinuityScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .deriveCriticalScopeResult,
      premises := [.establishedLimit, .criticalScopeAssessment,
        .criticalOrderScope, .criticalAgreementScope, .discontinuityScope],
      conclusion := .criticalResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateModelDefinitions =>
      [pageRange "pp. 718-720" "state equations (1a)-(3) and distinguish spin dimensionality nu from site count N"]
  | .stateFamilyVariation => [page 718 "identify nu as spin dimensionality"]
  | .stateNoncriticalTemperature => [pageRange "pp. 721-722" "state the T not equal Tc scope"]
  | .realizeSharedSetup => [pageRange "pp. 718-722" "reconstruct the large-parameter setup" .reconstructedStep]
  | .stateNormalizedPartition => [pageRange "pp. 718-719" "state equations (3)-(6)"]
  | .supplyConstraintCalculation => [page 719 "derive equations (7)-(11)" .reconstructedStep]
  | .deriveConstraintResult => [page 719 "read off factorization from equations (7)-(11)" .reconstructedStep]
  | .supplyStationaryCalculation => [pageRange "pp. 719-720" "derive equations (12)-(20)" .reconstructedStep]
  | .deriveStationaryResult => [page 719 "compare equations (16) and (18)" .reconstructedStep]
  | .supplyNormalizationCalculation => [page 720 "derive equations (21)-(25)" .reconstructedStep]
  | .deriveNormalizationResult => [page 720 "normalize equation (22) with equation (23)" .reconstructedStep]
  | .supplyRemainderCalculation => [page 720 "evaluate the last term of equation (24)" .reconstructedStep]
  | .deriveVanishingRemainder => [page 720 "state that the last term is zero"]
  | .realizeAsymptoticOrganization =>
      [page 720
        "separate suppression of the aggregate remainder from assembly of the full free-energy limit"
        .reconstructedStep]
  | .supplyLimitIdentification =>
      [page 720 "retain equation (24), remove its final remainder term, and identify equations (26)-(27) with Berlin-Kac" .reconstructedStep]
  | .establishSphericalLimit => [page 720 "conclude equation (27)" .reconstructedStep]
  | .retainCompleteDerivation => [pageRange "pp. 718-720" "assemble equations (1)-(27)" .reconstructedStep]
  | .supplyHighTemperatureCalculation => [pageRange "pp. 720-721" "calculate ten expansion terms" .reconstructedStep]
  | .deriveTenTermAgreement => [pageRange "pp. 720-721" "compare the ten terms with the spherical model"]
  | .stateLinearChainSetup => [page 720 "select the one-dimensional chain"]
  | .supplyBesselAsymptotic => [page 720 "use the modified-Bessel asymptotic in equation (28)"]
  | .supplyLinearChainCalculation => [page 720 "take nu to infinity in equation (28)" .reconstructedStep]
  | .deriveExactLinearChainLimit => [page 720 "obtain equation (29) and compare with Berlin-Kac"]
  | .importMSphericalTheorem => [page 721 "quote the m-spherical thermodynamic-equivalence theorem"]
  | .supplyInverseSiteEnergyCalculation =>
      [page 721 "supply the inverse-site-order energy calculation" .reconstructedStep]
  | .calculateInverseSiteEnergy => [page 721 "estimate the broken dashed-line interactions as order 1/N" .reconstructedStep]
  | .supplyContinuationAssessment =>
      [page 721 "supply the qualified continuation assessment"]
  | .retainContinuationExpectation => [page 721 "state that one might expect continuation"]
  | .stateUtilityAssessment =>
      [page 721 "state the proposed-use assessment"]
  | .stateUtilityAnchor => [page 721 "describe the exact limit as an anchor point"]
  | .stateApproximationTest => [page 721 "propose tests of approximation methods"]
  | .retainHeisenbergExpectation => [page 721 "propose a large-nu approximation to nu=3"]
  | .retainFiniteControlScope => [page 721 "retain the unsolved finite-dimensional problems"]
  | .stateCriticalScopeAssessment =>
      [pageRange "pp. 721-722" "state the Appendix scope assessment"]
  | .retainCriticalOrderScope => [pageRange "pp. 721-722" "distinguish the two limit orders in equation (A3)"]
  | .retainCriticalAgreementScope => [pageRange "pp. 721-722" "withhold equation (A2)"]
  | .retainDiscontinuityScope => [page 722 "state that ten series orders prove neither continuity nor discontinuity"]
  | .deriveCriticalScopeResult => [pageRange "pp. 721-722" "assemble the Appendix limitation" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def modelSetupRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modelFamilySetup, kind := .physicalDefinitions, dependsOn := [],
    steps := [.stateModelDefinitions, .stateFamilyVariation,
      .stateNoncriticalTemperature, .realizeSharedSetup],
    outputs := [.definitions, .familyVariation, .temperatureSetup,
      .sharedSetup] }

def freeEnergyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .normalizedPartitionFreeEnergy, kind := .paperDerivation,
    dependsOn := [.modelFamilySetup],
    steps := [.stateNormalizedPartition, .supplyConstraintCalculation,
      .deriveConstraintResult, .supplyStationaryCalculation,
      .deriveStationaryResult, .supplyNormalizationCalculation,
      .deriveNormalizationResult, .supplyRemainderCalculation,
      .deriveVanishingRemainder, .realizeAsymptoticOrganization,
      .supplyLimitIdentification,
      .establishSphericalLimit, .retainCompleteDerivation],
    outputs := [.asymptoticOrganization, .establishedLimit,
      .completeDerivation] }

def highTemperatureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .highTemperatureSupport, kind := .finiteOrderSupport,
    dependsOn := [.modelFamilySetup],
    steps := [.supplyHighTemperatureCalculation, .deriveTenTermAgreement],
    outputs := [.highTemperatureAgreement] }

def linearChainRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactLinearChainCheck, kind := .exactSpecialCase,
    dependsOn := [],
    steps := [.stateLinearChainSetup, .supplyBesselAsymptotic,
      .supplyLinearChainCalculation, .deriveExactLinearChainLimit],
    outputs := [.chainLimit] }

def mSphericalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .mSphericalHeuristic, kind := .importedTheoremHeuristic,
    dependsOn := [],
    steps := [.importMSphericalTheorem, .supplyInverseSiteEnergyCalculation,
      .calculateInverseSiteEnergy, .supplyContinuationAssessment,
      .retainContinuationExpectation],
    outputs := [.continuationExpectation] }

def utilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .proposedUses, kind := .authorProposal, dependsOn := [],
    steps := [.stateUtilityAssessment, .stateUtilityAnchor,
      .stateApproximationTest,
      .retainHeisenbergExpectation, .retainFiniteControlScope],
    outputs := [.heisenbergExpectation, .finiteControlScope] }

def criticalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .criticalIndexScope, kind := .openOrderOfLimitsObligation,
    dependsOn := [.normalizedPartitionFreeEnergy],
    steps := [.stateCriticalScopeAssessment, .retainCriticalOrderScope,
      .retainCriticalAgreementScope, .retainDiscontinuityScope,
      .deriveCriticalScopeResult],
    outputs := [.criticalResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [modelSetupRoute, freeEnergyRoute, highTemperatureRoute, linearChainRoute,
    mSphericalRoute, utilityRoute, criticalRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Stanley infinite-spin-dimensionality limit (1968)"
    sources := [originalPaper "complete article, pp. 718-722" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .establishedLimit }

def routedArgument : RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    modelSetupRoute.dependsOn = [] ∧
      freeEnergyRoute.dependsOn = [.modelFamilySetup] ∧
      highTemperatureRoute.dependsOn = [.modelFamilySetup] ∧
      linearChainRoute.dependsOn = [] ∧
      mSphericalRoute.dependsOn = [] ∧
      utilityRoute.dependsOn = [] ∧
      criticalRoute.dependsOn = [.normalizedPartitionFreeEnergy] := by
  native_decide

theorem model_and_free_energy_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateModelDefinitions =
        some ([], .definitions) ∧
      argument.stepRule? .stateFamilyVariation =
        some ([], .familyVariation) ∧
      argument.stepRule? .stateNoncriticalTemperature =
        some ([], .temperatureSetup) ∧
      argument.stepRule? .stateNormalizedPartition =
        some ([], .partitionSetup) ∧
      argument.stepRule? .supplyConstraintCalculation =
        some ([], .constraintCalculation) ∧
      argument.stepRule? .supplyStationaryCalculation =
        some ([], .stationaryCalculation) ∧
      argument.stepRule? .supplyNormalizationCalculation =
        some ([], .normalizationCalculation) ∧
      argument.stepRule? .supplyRemainderCalculation =
        some ([], .remainderCalculation) ∧
      argument.stepRule? .supplyLimitIdentification =
        some ([], .limitIdentification) := by
  native_decide

theorem support_and_heuristic_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyHighTemperatureCalculation =
        some ([], .highTemperatureCalculation) ∧
      argument.stepRule? .stateLinearChainSetup =
        some ([], .chainSetup) ∧
      argument.stepRule? .supplyBesselAsymptotic =
        some ([], .besselAsymptotic) ∧
      argument.stepRule? .supplyLinearChainCalculation =
        some ([], .chainCalculation) ∧
      argument.stepRule? .importMSphericalTheorem =
        some ([], .mSphericalTheorem) ∧
      argument.stepRule? .supplyInverseSiteEnergyCalculation =
        some ([], .inverseSiteEnergyCalculation) ∧
      argument.stepRule? .supplyContinuationAssessment =
        some ([], .continuationAssessment) := by
  native_decide

theorem utility_and_critical_source_assessments_are_independent_hypotheses :
    argument.stepRule? .stateUtilityAssessment =
        some ([], .utilityAssessment) ∧
      argument.stepRule? .stateCriticalScopeAssessment =
        some ([], .criticalScopeAssessment) := by
  native_decide

theorem free_energy_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .realizeSharedSetup =
        some ([.familyVariation, .temperatureSetup], .sharedSetup) ∧
      argument.stepRule? .deriveConstraintResult =
        some ([.definitions, .partitionSetup, .constraintCalculation],
          .constraintResult) ∧
      argument.stepRule? .deriveStationaryResult =
        some ([.constraintResult, .stationaryCalculation],
          .stationaryResult) ∧
      argument.stepRule? .deriveNormalizationResult =
        some ([.partitionSetup, .normalizationCalculation],
          .normalizationResult) ∧
      argument.stepRule? .deriveVanishingRemainder =
        some ([.stationaryResult, .remainderCalculation],
          .remainderResult) ∧
      argument.stepRule? .realizeAsymptoticOrganization =
        some ([.familyVariation, .temperatureSetup, .remainderResult],
          .asymptoticOrganization) ∧
      argument.stepRule? .establishSphericalLimit =
        some ([.sharedSetup, .asymptoticOrganization,
          .constraintResult, .stationaryResult, .normalizationResult,
          .remainderResult, .limitIdentification], .establishedLimit) ∧
      argument.stepRule? .retainCompleteDerivation =
        some ([.constraintResult, .stationaryResult,
          .normalizationResult, .remainderResult, .establishedLimit],
          .completeDerivation) := by
  native_decide

theorem support_and_heuristic_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveTenTermAgreement =
        some ([.definitions, .highTemperatureCalculation],
          .highTemperatureAgreement) ∧
      argument.stepRule? .deriveExactLinearChainLimit =
        some ([.chainSetup, .besselAsymptotic, .chainCalculation],
          .chainLimit) ∧
      argument.stepRule? .calculateInverseSiteEnergy =
        some ([.mSphericalTheorem, .inverseSiteEnergyCalculation],
          .inverseSiteEnergy) ∧
      argument.stepRule? .retainContinuationExpectation =
        some ([.mSphericalTheorem, .inverseSiteEnergy,
          .continuationAssessment], .continuationExpectation) ∧
      argument.stepRule? .stateUtilityAnchor =
        some ([.utilityAssessment], .utilityAnchor) ∧
      argument.stepRule? .stateApproximationTest =
        some ([.utilityAssessment], .approximationTest) ∧
      argument.stepRule? .retainHeisenbergExpectation =
        some ([.utilityAssessment], .heisenbergExpectation) ∧
      argument.stepRule? .retainFiniteControlScope =
        some ([.utilityAssessment], .finiteControlScope) := by
  native_decide

theorem critical_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .retainCriticalOrderScope =
        some ([.criticalScopeAssessment], .criticalOrderScope) ∧
      argument.stepRule? .retainCriticalAgreementScope =
        some ([.criticalScopeAssessment], .criticalAgreementScope) ∧
      argument.stepRule? .retainDiscontinuityScope =
        some ([.criticalScopeAssessment], .discontinuityScope) ∧
      argument.stepRule? .deriveCriticalScopeResult =
        some ([.establishedLimit, .criticalScopeAssessment,
          .criticalOrderScope, .criticalAgreementScope,
          .discontinuityScope], .criticalResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .establishedLimit .stateFamilyVariation ∧
      argument.ClaimReliesOnStep
        .establishedLimit .stateNoncriticalTemperature ∧
      argument.ClaimReliesOnStep .establishedLimit .realizeSharedSetup ∧
      argument.ClaimReliesOnStep .establishedLimit .deriveConstraintResult ∧
      argument.ClaimReliesOnStep .establishedLimit .deriveStationaryResult ∧
      argument.ClaimReliesOnStep
        .establishedLimit .deriveNormalizationResult ∧
      argument.ClaimReliesOnStep
        .establishedLimit .deriveVanishingRemainder ∧
      argument.ClaimReliesOnStep
        .highTemperatureAgreement .stateModelDefinitions ∧
      argument.ClaimReliesOnStep
        .criticalResult .establishSphericalLimit := by
  native_decide

theorem continuation_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .continuationExpectation .authorExpectation := by
  decide

theorem critical_result_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .criticalResult .openObligation := by
  decide

end PhysicsLogic.Papers.Stanley1968
