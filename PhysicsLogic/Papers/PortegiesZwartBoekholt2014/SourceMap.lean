import PhysicsLogic.Logic.Route

/-!
# Portegies Zwart and Boekholt 2014 Source Map

Auxiliary provenance for the convergence, individual disagreement, ensemble
recovery, and extrapolation-scope routes. Formal semantics are in
`PhysicsLogic.Papers.PortegiesZwartBoekholt2014`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PortegiesZwartBoekholt2014

open PhysicsLogic.Logic

inductive Atom where
  | convergenceCriterionSetup
  | arbitraryPrecisionValidationCalculation
  | convergedReferenceMethod
  | individualComparisonConditions
  | individualComparisonSetup
  | trajectoryDeterminismRealization
  | individualDivergenceCalculation
  | individualTrajectoryDisagreement
  | pointPredictionReliabilityBridge
  | individualPointPredictionUnreliable
  | sharedFinitePrecisionPredictabilityLimit
  | ensembleComparisonConditions
  | ensembleComparisonSetup
  | ensembleDistributionCalculation
  | statisticalIndistinguishability
  | ensembleReliabilityBridge
  | ensembleStatisticalRecovery
  | extrapolationScopeQualification
deriving DecidableEq, Repr

inductive ClaimId where
  | convergenceSetup
  | validationCalculation
  | convergedReference
  | individualConditions
  | individualSetup
  | trajectoryDeterminism
  | divergenceCalculation
  | individualDisagreement
  | predictionBridge
  | pointPredictionFailure
  | sharedLimit
  | ensembleConditions
  | ensembleSetup
  | distributionCalculation
  | statisticalAgreement
  | ensembleBridge
  | ensembleRecovery
  | scopeQualification
deriving DecidableEq, Repr

inductive StepId where
  | stateConvergenceSetup
  | supplyValidationCalculation
  | deriveConvergedReference
  | stateIndividualConditions
  | deriveIndividualSetup
  | supplyTrajectoryDeterminism
  | supplyDivergenceCalculation
  | deriveIndividualDisagreement
  | supplyPredictionBridge
  | derivePointPredictionFailure
  | realizeSharedPredictabilityLimit
  | stateEnsembleConditions
  | deriveEnsembleSetup
  | supplyDistributionCalculation
  | deriveStatisticalAgreement
  | supplyEnsembleBridge
  | deriveEnsembleRecovery
  | stateScopeQualification
deriving DecidableEq, Repr

inductive RouteId where
  | arbitraryPrecisionConvergence
  | individualTrajectoryComparison
  | ensembleStatisticalRecovery
  | extrapolationScope
deriving DecidableEq, Repr

inductive RouteKind where
  | stepAndWordLengthConvergence
  | convergedVersusApproximateTrajectory
  | distributionLevelValidation
  | testedDomainBoundary
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "S. Portegies Zwart and T. Boekholt, On the minimal accuracy required for simulating self-gravitating systems by means of direct N-body methods, arXiv:1402.6713v1 (2014)"
    locator := locator
    relation := relation }

def sourceSection
    (name description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("Section " ++ name ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .convergenceSetup .convergenceCriterionSetup .setupPremise
      [sourceSection "2, eq. (1)"
        "retain the 6N-normalized phase-space distance, all-times 10^-p criterion, and selected N=3, p=3 validation branch"],
    paperClaim .validationCalculation
      .arbitraryPrecisionValidationCalculation .intermediate
      [sourceSection "2"
        "reduce Bulirsch-Stoer tolerance and increase word length, including the unstable triangular validation"
        .reconstructedStep],
    paperClaim .convergedReference .convergedReferenceMethod .mainConclusion
      [sourceSection "2"
        "obtain a reference solution independent of time step and word length at the selected precision"],
    paperClaim .individualConditions .individualComparisonConditions
      .setupPremise
      [sourceSection "3"
        "use identical initial realizations for approximate and converged three-body integrations"],
    paperClaim .individualSetup .individualComparisonSetup .intermediate
      [sourceSection "Sections 2-3"
        "combine the converged Brutus reference with same-realization comparison conditions"
        .reconstructedStep],
    paperClaim .trajectoryDeterminism .trajectoryDeterminismRealization
      .intermediate
      [sourceSection "Sections 1-2"
        "realize exact Newtonian equations of motion as forward uniqueness at the selected reference state and time"
        .reconstructedStep],
    paperClaim .divergenceCalculation .individualDivergenceCalculation
      .intermediate
      [sourceSection "3, Fig. 1"
        "compare approximate and converged dissolution outcomes"
        .reconstructedStep],
    paperClaim .individualDisagreement .individualTrajectoryDisagreement
      .mainConclusion
      [sourceSection "3, Fig. 1"
        "about half the selected individual Hermite results diverge to different binary and escaper properties"],
    paperClaim .predictionBridge .pointPredictionReliabilityBridge
      .intermediate
      [sourceSection "1"
        "connect exponential divergence to loss of individual numerical predicting power"
        .reconstructedStep],
    paperClaim .pointPredictionFailure
      .individualPointPredictionUnreliable .mainConclusion
      [sourceSection "Abstract; Sections 1 and 4"
        "individual solutions from common methods are unreliable after divergence"],
    paperClaim .sharedLimit .sharedFinitePrecisionPredictabilityLimit
      .mainConclusion
      [sourceSection "Sections 1-3"
        "deterministic dynamics plus finite numerical resolution and calculated divergence excludes the selected point prediction"
        .reconstructedStep],
    paperClaim .ensembleConditions .ensembleComparisonConditions
      .setupPremise
      [sourceSection "3"
        "cross cold/virialized Plummer data with equal/1:2:4 masses, generate four 10^4-member ensembles, and define first integral-time escape by kinetic energy exceeding absolute potential energy, radius above twice initial virial radius, outward motion, and a bound remaining binary"],
    paperClaim .ensembleSetup .ensembleComparisonSetup .intermediate
      [sourceSection "Sections 2-3"
        "combine the converged Brutus reference with selected ensemble conditions"
        .reconstructedStep],
    paperClaim .distributionCalculation .ensembleDistributionCalculation
      .intermediate
      [sourceSection "3, Figs. 2-3"
        "calculate dissolution and final-property distributions, retain eta <= 1/8 versus eta >= 1/4, majority-only 1/10 energy control, and four survival half-lives 95, 63, 42, 26 through approximately 50 crossing times"
        .reconstructedStep],
    paperClaim .statisticalAgreement .statisticalIndistinguishability
      .evidence
      [sourceSection "3, Figs. 2-3"
        "selected distributions are statistically indistinguishable for eta at or below the reported threshold"],
    paperClaim .ensembleBridge .ensembleReliabilityBridge .intermediate
      [sourceSection "4"
        "interpret statistical agreement under the energy condition as scientific reliability"
        .reconstructedStep],
    paperClaim .ensembleRecovery .ensembleStatisticalRecovery
      .mainConclusion
      [sourceSection "Abstract; Section 4"
        "selected approximate resonant-three-body ensembles retain the physical first-escape criterion, four-class protocol, and majority-qualified energy control while reproducing the converged ensemble statistics"],
    paperClaim .scopeQualification .extrapolationScopeQualification
      .intermediate
      [sourceSection "4"
        "other direct methods, collisionless systems, and N greater than three require independent testing"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateConvergenceSetup, premises := [],
      conclusion := .convergenceSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyValidationCalculation,
      premises := [],
      conclusion := .validationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConvergedReference,
      premises := [.convergenceSetup, .validationCalculation],
      conclusion := .convergedReference,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateIndividualConditions, premises := [],
      conclusion := .individualConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveIndividualSetup,
      premises := [.convergedReference, .individualConditions],
      conclusion := .individualSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyTrajectoryDeterminism,
      premises := [],
      conclusion := .trajectoryDeterminism, inference := .introduce,
      justification := .importedResult },
    { id := .supplyDivergenceCalculation,
      premises := [],
      conclusion := .divergenceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIndividualDisagreement,
      premises := [.individualSetup, .divergenceCalculation],
      conclusion := .individualDisagreement,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyPredictionBridge,
      premises := [],
      conclusion := .predictionBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .derivePointPredictionFailure,
      premises := [.individualDisagreement, .predictionBridge],
      conclusion := .pointPredictionFailure,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .realizeSharedPredictabilityLimit,
      premises := [.individualSetup, .trajectoryDeterminism,
        .divergenceCalculation, .predictionBridge],
      conclusion := .sharedLimit, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateEnsembleConditions, premises := [],
      conclusion := .ensembleConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveEnsembleSetup,
      premises := [.convergedReference, .ensembleConditions],
      conclusion := .ensembleSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyDistributionCalculation,
      premises := [],
      conclusion := .distributionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStatisticalAgreement,
      premises := [.ensembleSetup, .distributionCalculation],
      conclusion := .statisticalAgreement,
      inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .supplyEnsembleBridge,
      premises := [],
      conclusion := .ensembleBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveEnsembleRecovery,
      premises := [.ensembleSetup, .distributionCalculation,
        .statisticalAgreement, .ensembleBridge],
      conclusion := .ensembleRecovery,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateScopeQualification, premises := [],
      conclusion := .scopeQualification, inference := .introduce,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateConvergenceSetup =>
      [sourceSection "2"
        "define equation (1), the 10^-p criterion, and the N=3, p=3 branch"]
  | .supplyValidationCalculation =>
      [sourceSection "2" "perform the tolerance and word-length sequence"
        .reconstructedStep]
  | .deriveConvergedReference =>
      [sourceSection "2" "identify digits independent of numerical controls"
        .reconstructedStep]
  | .stateIndividualConditions =>
      [sourceSection "3" "pair approximate and converged runs by initial realization"]
  | .deriveIndividualSetup =>
      [sourceSection "Sections 2-3"
        "combine the checked converged reference with raw comparison conditions"
        .reconstructedStep]
  | .supplyTrajectoryDeterminism =>
      [sourceSection "Sections 1-2"
        "supply selected-state forward uniqueness of the exact Newtonian reference relation"
        .reconstructedStep]
  | .supplyDivergenceCalculation =>
      [sourceSection "3" "compare individual dissolution outcomes"
        .reconstructedStep]
  | .deriveIndividualDisagreement =>
      [sourceSection "3, Fig. 1" "read the off-diagonal individual outcomes"
        .reconstructedStep]
  | .supplyPredictionBridge =>
      [sourceSection "1" "state the individual predicting-power interpretation"]
  | .derivePointPredictionFailure =>
      [sourceSection "Abstract; Section 4" "conclude individual unreliability"
        .reconstructedStep]
  | .realizeSharedPredictabilityLimit =>
      [sourceSection "Sections 1-3" "assemble the finite-precision point-prediction reductio"
        .reconstructedStep]
  | .stateEnsembleConditions =>
      [sourceSection "3" "construct the four 10^4-member ensembles"]
  | .deriveEnsembleSetup =>
      [sourceSection "Sections 2-3"
        "combine the checked converged reference with selected ensemble conditions"
        .reconstructedStep]
  | .supplyDistributionCalculation =>
      [sourceSection "3, Figs. 2-3" "calculate and compare output distributions"
        .reconstructedStep]
  | .deriveStatisticalAgreement =>
      [sourceSection "3" "apply symmetry and Kolmogorov-Smirnov comparisons"]
  | .supplyEnsembleBridge =>
      [sourceSection "4" "interpret the tested agreement under energy control"]
  | .deriveEnsembleRecovery =>
      [sourceSection "4" "conclude selected ensemble-level reliability"
        .reconstructedStep]
  | .stateScopeQualification =>
      [sourceSection "4" "retain explicit conjectural extensions"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def convergenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .arbitraryPrecisionConvergence,
    kind := .stepAndWordLengthConvergence, dependsOn := [],
    steps := [.stateConvergenceSetup, .supplyValidationCalculation,
      .deriveConvergedReference],
    outputs := [.convergedReference] }

def individualRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .individualTrajectoryComparison,
    kind := .convergedVersusApproximateTrajectory,
    dependsOn := [.arbitraryPrecisionConvergence],
    steps := [.stateIndividualConditions, .deriveIndividualSetup,
      .supplyTrajectoryDeterminism, .supplyDivergenceCalculation,
      .deriveIndividualDisagreement, .supplyPredictionBridge,
      .derivePointPredictionFailure, .realizeSharedPredictabilityLimit],
    outputs := [.individualDisagreement, .pointPredictionFailure,
      .sharedLimit] }

def ensembleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ensembleStatisticalRecovery,
    kind := .distributionLevelValidation,
    dependsOn := [.arbitraryPrecisionConvergence],
    steps := [.stateEnsembleConditions, .deriveEnsembleSetup,
      .supplyDistributionCalculation, .deriveStatisticalAgreement,
      .supplyEnsembleBridge, .deriveEnsembleRecovery],
    outputs := [.statisticalAgreement, .ensembleRecovery] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .extrapolationScope, kind := .testedDomainBoundary,
    dependsOn := [],
    steps := [.stateScopeQualification],
    outputs := [.scopeQualification] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [convergenceRoute, individualRoute, ensembleRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Portegies Zwart-Boekholt individual and ensemble N-body reliability (2014)"
    sources :=
      [originalPaper "complete arXiv v1 manuscript" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .ensembleRecovery }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    convergenceRoute.dependsOn = [] /\
      individualRoute.dependsOn = [.arbitraryPrecisionConvergence] /\
      ensembleRoute.dependsOn = [.arbitraryPrecisionConvergence] /\
      scopeRoute.dependsOn = [] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyValidationCalculation =
        some ([], .validationCalculation) /\
      argument.stepRule? .stateIndividualConditions =
        some ([], .individualConditions) /\
      argument.stepRule? .supplyTrajectoryDeterminism =
        some ([], .trajectoryDeterminism) /\
      argument.stepRule? .supplyDivergenceCalculation =
        some ([], .divergenceCalculation) /\
      argument.stepRule? .supplyPredictionBridge =
        some ([], .predictionBridge) /\
      argument.stepRule? .stateEnsembleConditions =
        some ([], .ensembleConditions) /\
      argument.stepRule? .supplyDistributionCalculation =
        some ([], .distributionCalculation) /\
      argument.stepRule? .supplyEnsembleBridge =
        some ([], .ensembleBridge) /\
      argument.stepRule? .stateScopeQualification =
        some ([], .scopeQualification) := by
  native_decide

theorem dependent_setups_consume_checked_converged_reference :
    argument.stepRule? .deriveIndividualSetup =
        some ([.convergedReference, .individualConditions],
          .individualSetup) /\
      argument.stepRule? .deriveEnsembleSetup =
        some ([.convergedReference, .ensembleConditions],
          .ensembleSetup) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveConvergedReference =
        some ([.convergenceSetup, .validationCalculation],
          .convergedReference) /\
      argument.stepRule? .deriveIndividualDisagreement =
        some ([.individualSetup, .divergenceCalculation],
          .individualDisagreement) /\
      argument.stepRule? .derivePointPredictionFailure =
        some ([.individualDisagreement, .predictionBridge],
          .pointPredictionFailure) /\
      argument.stepRule? .realizeSharedPredictabilityLimit =
        some ([.individualSetup, .trajectoryDeterminism,
          .divergenceCalculation, .predictionBridge], .sharedLimit) /\
      argument.stepRule? .deriveStatisticalAgreement =
        some ([.ensembleSetup, .distributionCalculation],
          .statisticalAgreement) /\
      argument.stepRule? .deriveEnsembleRecovery =
        some ([.ensembleSetup, .distributionCalculation,
          .statisticalAgreement, .ensembleBridge], .ensembleRecovery) := by
  native_decide

theorem dependent_routes_consume_checked_outputs :
    argument.ClaimReliesOnStep
        .individualSetup .deriveConvergedReference /\
      argument.ClaimReliesOnStep
        .ensembleSetup .deriveConvergedReference /\
      argument.ClaimReliesOnStep
        .pointPredictionFailure .deriveIndividualDisagreement /\
      argument.ClaimReliesOnStep
        .ensembleRecovery .deriveStatisticalAgreement := by
  native_decide

theorem extrapolation_scope_is_independent_of_tested_recovery :
    scopeRoute.dependsOn = [] /\
      argument.stepRule? .stateScopeQualification =
        some ([], .scopeQualification) := by
  native_decide

theorem extrapolation_retains_unresolved_status :
    argument.ClaimReliesOnJustification
      .scopeQualification .openObligation := by
  decide

end PhysicsLogic.Papers.PortegiesZwartBoekholt2014
