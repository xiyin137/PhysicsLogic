import PhysicsLogic.Logic.Route

/-!
# Weinberg 1987 Source Map

This auxiliary module records source provenance, paper order, and epistemic
status for the original four-page journal article. The physical semantics and
checked deductions are in `PhysicsLogic.Papers.Weinberg1987`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Weinberg1987

open PhysicsLogic.Logic

inductive Atom where
  | modelAndSelectionSetup
  | conditioningInputs
  | boundSystemCriterion
  | selectionConclusion
  | sphericalCollapseSetup
  | nonlinearCollapseCalculation
  | nonlinearCollapseBound
  | perturbationDistributionSetup
  | maximumStrengthBoundCalculation
  | maximumStrengthAnthropicCap
  | linearAnalysisCalculation
  | linearThresholdMismatch
  | highRedshiftSetup
  | collapseTimeRedshiftCalculation
  | quasarNumericalEvaluation
  | quasarEmpiricalBound
  | intrinsicVacuumDistributionAssumption
  | smoothDistributionSetup
  | nearBoundExpectationBridge
  | nearBoundExpectation
  | phenomenologicalBenefitCalculation
  | distributionAndBenefitConclusion
  | explanatoryFailureInputs
  | conditionalExplanatoryFailure
  | qualifiedScope
  | qualifiedPaperConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | selectionSetup
  | conditioning
  | systemCriterion
  | selectedBound
  | collapseSetup
  | nonlinearCalculation
  | nonlinearBound
  | perturbationDistribution
  | maximumCalculation
  | anthropicCap
  | linearCalculation
  | linearMismatch
  | redshiftSetup
  | redshiftCalculation
  | numericalEvaluation
  | empiricalBound
  | intrinsicAssumption
  | distributionSetup
  | expectationBridge
  | expectation
  | benefitCalculation
  | distributionConclusion
  | failureInputs
  | explanatoryFailure
  | scope
  | finalConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateSelectionSetup
  | stateConditioning
  | stateSystemCriterion
  | deriveSelectedBound
  | stateCollapseSetup
  | supplyNonlinearCalculation
  | deriveNonlinearBound
  | statePerturbationDistribution
  | supplyMaximumCalculation
  | deriveAnthropicCap
  | supplyLinearCalculation
  | deriveLinearMismatch
  | stateRedshiftSetup
  | supplyRedshiftCalculation
  | supplyNumericalEvaluation
  | deriveEmpiricalBound
  | stateIntrinsicAssumption
  | deriveDistributionSetup
  | stateExpectationBridge
  | deriveExpectation
  | supplyBenefitCalculation
  | deriveDistributionConclusion
  | stateFailureInputs
  | deriveExplanatoryFailure
  | stateScope
  | assembleQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | observerSelection
  | nonlinearSphericalCollapse
  | maximumStrengthAnthropicCap
  | linearComparison
  | quasarEmpiricalBound
  | intrinsicDistribution
  | explanatoryAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | observerConditionedBound
  | nonlinearOverdensityCollapse
  | maximumPerturbationCapConversion
  | rejectedLinearThreshold
  | redshiftCalibratedEmpiricalBound
  | distributionDependentExpectation
  | conditionalExplanatoryFailure
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Steven Weinberg, Anthropic Bound on the Cosmological Constant, Physical Review Letters 59 (1987) 2607-2610"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .selectionSetup .modelAndSelectionSetup .setupPremise
      [originalPaper 2607
        "restrict to positive vacuum energy in a continually expanding, spatially flat, matter-dominated big-bang model with initially small perturbations"],
    paperClaim .conditioning .conditioningInputs .setupPremise
      [originalPaper 2607
        "condition the observed cosmological constant on compatibility with the appearance of observers"
        .normalizedStatement],
    paperClaim .systemCriterion .boundSystemCriterion .intermediate
      [originalPaper 2607
        "identify the relevant anthropic condition with prior formation of sufficiently large gravitationally bound systems, after which positive vacuum energy is dynamically irrelevant"],
    paperClaim .selectedBound .selectionConclusion .mainConclusion
      [originalPaper 2607
        "the selected world remains prior-admissible, observer-compatible, and inside the bound because a sufficiently large bound system can form"
        .reconstructedStep],

    paperClaim .collapseSetup .sphericalCollapseSetup .setupPremise
      [originalPaper 2608
        "model a uniform spherical overdensity by a positively curved Robertson-Walker interior on the smooth early-time branch"],
    paperClaim .nonlinearCalculation .nonlinearCollapseCalculation
      .intermediate
      [originalPaper 2608
        "retain value-level equations (1)-(7): the Friedmann equation, vacuum-density conversion, mass conservation, early-time perturbation-strength limit, curvature relation, minimum-expansion condition, and nonlinear condensation bound"
        .reconstructedStep],
    paperClaim .nonlinearBound .nonlinearCollapseBound .mainConclusion
      [originalPaper 2608
        "equation (7): in the stated spherical setup, gravitational condensation is equivalent to vacuum density lying below 500/729 times the perturbation-strength parameter, with the selected readout linked to the same world and perturbation"],

    paperClaim .perturbationDistribution .perturbationDistributionSetup
      .setupPremise
      [originalPaper 2609
        "introduce the actual perturbation distribution and its maximum strength before using observations to constrain that maximum"],
    paperClaim .maximumCalculation .maximumStrengthBoundCalculation
      .intermediate
      [originalPaper 2608
        "use equation (7) together with the maximum perturbation strength to calculate the anthropic upper bound"
        .reconstructedStep],
    paperClaim .anthropicCap .maximumStrengthAnthropicCap .mainConclusion
      [originalPaper 2608
        "if the perturbation strength has an upper bound independent of vacuum energy, equation (7) supplies the anthropic upper bound on vacuum density"
        .reconstructedStep],

    paperClaim .linearCalculation .linearAnalysisCalculation .intermediate
      [originalPaper 2608
        "solve the linear density-contrast equation and infer the guessed coefficient 2.97"
        .reconstructedStep],
    paperClaim .linearMismatch .linearThresholdMismatch .mainConclusion
      [originalPaper 2608
        "the linear estimate differs sharply from equation (7), demonstrating the inadequacy of the linear method for the collapse threshold"],

    paperClaim .redshiftSetup .highRedshiftSetup .setupPremise
      [originalPaper 2609
        "use an observed sufficiently large gravitational condensation at redshift z_c"],
    paperClaim .redshiftCalculation .collapseTimeRedshiftCalculation
      .intermediate
      [originalPaper 2609
        "combine the collapse-time lower bound (8) with the redshift-time upper bound (9) to obtain equation (10)"
        .reconstructedStep],
    paperClaim .numericalEvaluation .quasarNumericalEvaluation
      .intermediate
      [originalPaper 2609
        "insert z_c = 4.5 into equation (10)"],
    paperClaim .empiricalBound .quasarEmpiricalBound .mainConclusion
      [originalPaper 2609
        "known quasars imply that the anthropic upper bound is at least 550 times the present matter density"],

    paperClaim .intrinsicAssumption
      .intrinsicVacuumDistributionAssumption .setupPremise
      [originalPaper 2609
        "separate the intrinsic vacuum-density distribution from the actual perturbation distribution and assume it is smooth and featureless below the computed cap, with natural scale set by Planck physics"],
    paperClaim .distributionSetup .smoothDistributionSetup .intermediate
      [originalPaper 2609
        "combine the actual perturbation distribution, computed anthropic cap, and distinct intrinsic-distribution assumption"
        .reconstructedStep],
    paperClaim .expectationBridge .nearBoundExpectationBridge .intermediate
      [originalPaper 2609
        "interpret the smooth intrinsic distribution as making values within one or two orders of the upper bound likely"
        .normalizedStatement],
    paperClaim .expectation .nearBoundExpectation .mainConclusion
      [originalPaper 2609
        "expect the selected positive vacuum density to lie within one or two orders of its anthropic cap"],
    paperClaim .benefitCalculation .phenomenologicalBenefitCalculation
      .intermediate
      [originalPaper 2609
        "assess the missing-mass and cosmic-age consequences of a vacuum density near the cap"
        .reconstructedStep],
    paperClaim .distributionConclusion .distributionAndBenefitConclusion
      .mainConclusion
      [originalPaper 2609
        "a near-cap value could aid both flat-universe mass accounting and the age problem"],

    paperClaim .failureInputs .explanatoryFailureInputs .setupPremise
      [originalPaper 2609
        "state the smooth-distribution expectation, the galaxy-count and possible higher-redshift challenges, and the criterion for explanatory failure"
        .normalizedStatement],
    paperClaim .explanatoryFailure .conditionalExplanatoryFailure
      .mainConclusion
      [originalPaper 2609
        "if the observed value remains at least three orders below the anthropic bound, anthropic selection does not explain its smallness"],
    paperClaim .scope .qualifiedScope .intermediate
      [originalPaper 2607
        "restrict the calculation to positive cosmological constant and nonrecollapsing cosmologies",
       originalPaper 2609
        "leave the primordial perturbation distribution and interpretation of the observational data unsettled"],
    paperClaim .finalConclusion .qualifiedPaperConclusion .mainConclusion
      [originalPaper 2610
        "retain the large empirical bound, distribution-dependent expectation, possible missing-mass and age benefits, and only a conditional failure verdict"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSelectionSetup, premises := [],
      conclusion := .selectionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateConditioning, premises := [],
      conclusion := .conditioning, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateSystemCriterion, premises := [],
      conclusion := .systemCriterion, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveSelectedBound,
      premises := [.selectionSetup, .conditioning, .systemCriterion],
      conclusion := .selectedBound, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCollapseSetup, premises := [],
      conclusion := .collapseSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyNonlinearCalculation, premises := [],
      conclusion := .nonlinearCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveNonlinearBound,
      premises := [.collapseSetup, .nonlinearCalculation],
      conclusion := .nonlinearBound, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePerturbationDistribution, premises := [],
      conclusion := .perturbationDistribution, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMaximumCalculation, premises := [],
      conclusion := .maximumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAnthropicCap,
      premises := [.nonlinearBound, .perturbationDistribution,
        .maximumCalculation],
      conclusion := .anthropicCap, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyLinearCalculation, premises := [],
      conclusion := .linearCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveLinearMismatch,
      premises := [.nonlinearBound, .linearCalculation],
      conclusion := .linearMismatch, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRedshiftSetup, premises := [],
      conclusion := .redshiftSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRedshiftCalculation, premises := [],
      conclusion := .redshiftCalculation, inference := .computation,
      justification := .importedResult },
    { id := .supplyNumericalEvaluation, premises := [],
      conclusion := .numericalEvaluation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEmpiricalBound,
      premises :=
        [.redshiftSetup, .perturbationDistribution, .anthropicCap,
          .redshiftCalculation, .numericalEvaluation],
      conclusion := .empiricalBound, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateIntrinsicAssumption, premises := [],
      conclusion := .intrinsicAssumption, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveDistributionSetup,
      premises := [.perturbationDistribution, .anthropicCap,
        .intrinsicAssumption],
      conclusion := .distributionSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .stateExpectationBridge, premises := [],
      conclusion := .expectationBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveExpectation,
      premises := [.distributionSetup, .expectationBridge],
      conclusion := .expectation, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .supplyBenefitCalculation, premises := [],
      conclusion := .benefitCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveDistributionConclusion,
      premises := [.expectation, .benefitCalculation],
      conclusion := .distributionConclusion,
      inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .stateFailureInputs, premises := [],
      conclusion := .failureInputs, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveExplanatoryFailure,
      premises := [.distributionConclusion, .failureInputs],
      conclusion := .explanatoryFailure,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleQualifiedConclusion,
      premises :=
        [.selectedBound, .nonlinearBound, .linearMismatch,
          .empiricalBound, .distributionConclusion,
          .explanatoryFailure, .scope],
      conclusion := .finalConclusion,
      inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateSelectionSetup =>
      [originalPaper 2607 "state the positive-vacuum cosmological scope"
        .reconstructedStep]
  | .stateConditioning =>
      [originalPaper 2607 "condition on observer compatibility"
        .reconstructedStep]
  | .stateSystemCriterion =>
      [originalPaper 2607 "select bound-system formation as the condition"
        .reconstructedStep]
  | .deriveSelectedBound =>
      [originalPaper 2607 "derive the observer-compatible bound"
        .reconstructedStep]
  | .stateCollapseSetup =>
      [originalPaper 2608 "state the spherical-overdensity model"
        .reconstructedStep]
  | .supplyNonlinearCalculation =>
      [originalPaper 2608 "perform equations (1)-(7)"
        .reconstructedStep]
  | .deriveNonlinearBound =>
      [originalPaper 2608 "obtain equation (7)"
        .reconstructedStep]
  | .statePerturbationDistribution =>
      [originalPaper 2609 "state the actual perturbation distribution and its maximum"]
  | .supplyMaximumCalculation =>
      [originalPaper 2608 "convert equation (7) into the maximum-strength cap"
        .reconstructedStep]
  | .deriveAnthropicCap =>
      [originalPaper 2608 "retain the anthropic upper bound from the nonlinear threshold"
        .reconstructedStep]
  | .supplyLinearCalculation =>
      [originalPaper 2608 "perform the linear comparison"
        .reconstructedStep]
  | .deriveLinearMismatch =>
      [originalPaper 2608 "compare 2.97 with 500/729"
        .reconstructedStep]
  | .stateRedshiftSetup =>
      [originalPaper 2609 "introduce high-redshift condensations"
        .reconstructedStep]
  | .supplyRedshiftCalculation =>
      [originalPaper 2609 "combine equations (8) and (9)"
        .reconstructedStep]
  | .supplyNumericalEvaluation =>
      [originalPaper 2609 "evaluate equation (10) at z_c = 4.5"
        .reconstructedStep]
  | .deriveEmpiricalBound =>
      [originalPaper 2609 "obtain the factor-550 lower bound"
        .reconstructedStep]
  | .stateIntrinsicAssumption =>
      [originalPaper 2609
        "state the distinct smooth intrinsic vacuum distribution below the computed cap"]
  | .deriveDistributionSetup =>
      [originalPaper 2609
        "combine the actual perturbation distribution, cap, and intrinsic prior"
        .reconstructedStep]
  | .stateExpectationBridge =>
      [originalPaper 2609 "map smoothness to a near-cap expectation"
        .reconstructedStep]
  | .deriveExpectation =>
      [originalPaper 2609 "state the one-to-two-order expectation"
        .reconstructedStep]
  | .supplyBenefitCalculation =>
      [originalPaper 2609 "assess mass and age implications"
        .reconstructedStep]
  | .deriveDistributionConclusion =>
      [originalPaper 2609 "retain both possible benefits"
        .reconstructedStep]
  | .stateFailureInputs =>
      [originalPaper 2609 "state the observational challenge condition"
        .reconstructedStep]
  | .deriveExplanatoryFailure =>
      [originalPaper 2609 "derive conditional explanatory failure"
        .reconstructedStep]
  | .stateScope =>
      [originalPaper 2607 "retain sign and recollapse restrictions",
       originalPaper 2609 "retain distributional and observational uncertainty"]
  | .assembleQualifiedConclusion =>
      [originalPaper 2610 "assemble the qualified conclusion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def observerSelectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observerSelection,
    kind := .observerConditionedBound,
    dependsOn := [],
    steps :=
      [.stateSelectionSetup, .stateConditioning,
        .stateSystemCriterion, .deriveSelectedBound],
    outputs := [.selectedBound] }

def nonlinearCollapseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonlinearSphericalCollapse,
    kind := .nonlinearOverdensityCollapse,
    dependsOn := [],
    steps :=
      [.stateCollapseSetup, .supplyNonlinearCalculation,
        .deriveNonlinearBound],
    outputs := [.nonlinearBound] }

def maximumStrengthCapRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .maximumStrengthAnthropicCap,
    kind := .maximumPerturbationCapConversion,
    dependsOn := [.nonlinearSphericalCollapse],
    steps :=
      [.statePerturbationDistribution, .supplyMaximumCalculation,
        .deriveAnthropicCap],
    outputs := [.perturbationDistribution, .anthropicCap] }

def linearComparisonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearComparison,
    kind := .rejectedLinearThreshold,
    dependsOn := [.nonlinearSphericalCollapse],
    steps :=
      [.supplyLinearCalculation, .deriveLinearMismatch],
    outputs := [.linearMismatch] }

def quasarBoundRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasarEmpiricalBound,
    kind := .redshiftCalibratedEmpiricalBound,
    dependsOn := [.maximumStrengthAnthropicCap],
    steps :=
      [.stateRedshiftSetup, .supplyRedshiftCalculation,
        .supplyNumericalEvaluation, .deriveEmpiricalBound],
    outputs := [.empiricalBound] }

def intrinsicDistributionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .intrinsicDistribution,
    kind := .distributionDependentExpectation,
    dependsOn := [.maximumStrengthAnthropicCap],
    steps :=
      [.stateIntrinsicAssumption, .deriveDistributionSetup,
        .stateExpectationBridge,
        .deriveExpectation, .supplyBenefitCalculation,
        .deriveDistributionConclusion],
    outputs := [.distributionConclusion] }

def explanatoryAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .explanatoryAssessment,
    kind := .conditionalExplanatoryFailure,
    dependsOn :=
      [.observerSelection, .nonlinearSphericalCollapse,
        .linearComparison, .quasarEmpiricalBound,
        .intrinsicDistribution],
    steps :=
      [.stateFailureInputs, .deriveExplanatoryFailure,
        .stateScope, .assembleQualifiedConclusion],
    outputs := [.finalConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [observerSelectionRoute, nonlinearCollapseRoute, maximumStrengthCapRoute,
    linearComparisonRoute, quasarBoundRoute,
    intrinsicDistributionRoute, explanatoryAssessmentRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Weinberg's anthropic bound on positive vacuum energy (1987)"
    sources :=
      [originalPaper 2607 "complete original journal article, pp. 2607-2610"]
    claims := claims
    steps := steps
    mainConclusion := .finalConclusion }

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
    observerSelectionRoute.dependsOn = [] ∧
      nonlinearCollapseRoute.dependsOn = [] ∧
      maximumStrengthCapRoute.dependsOn =
        [.nonlinearSphericalCollapse] ∧
      linearComparisonRoute.dependsOn =
        [.nonlinearSphericalCollapse] ∧
      quasarBoundRoute.dependsOn =
        [.maximumStrengthAnthropicCap] ∧
      intrinsicDistributionRoute.dependsOn =
        [.maximumStrengthAnthropicCap] ∧
      explanatoryAssessmentRoute.dependsOn =
        [.observerSelection, .nonlinearSphericalCollapse,
          .linearComparison, .quasarEmpiricalBound,
          .intrinsicDistribution] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds observerSelectionRoute = [] ∧
      routedArgument.routeDependencyIds nonlinearCollapseRoute = [] ∧
      routedArgument.routeDependencyIds maximumStrengthCapRoute =
        [.nonlinearSphericalCollapse] ∧
      routedArgument.routeDependencyIds linearComparisonRoute =
        [.nonlinearSphericalCollapse] ∧
      routedArgument.routeDependencyIds quasarBoundRoute =
        [.maximumStrengthAnthropicCap, .nonlinearSphericalCollapse] ∧
      routedArgument.routeDependencyIds intrinsicDistributionRoute =
        [.maximumStrengthAnthropicCap, .nonlinearSphericalCollapse] ∧
      routedArgument.routeDependencyIds explanatoryAssessmentRoute =
        [.observerSelection, .nonlinearSphericalCollapse,
          .linearComparison, .quasarEmpiricalBound,
          .intrinsicDistribution, .maximumStrengthAnthropicCap] := by
  native_decide

theorem routes_expose_exact_interfaces :
    observerSelectionRoute.outputs = [.selectedBound] ∧
      nonlinearCollapseRoute.outputs = [.nonlinearBound] ∧
      maximumStrengthCapRoute.outputs =
        [.perturbationDistribution, .anthropicCap] ∧
      linearComparisonRoute.outputs = [.linearMismatch] ∧
      quasarBoundRoute.outputs = [.empiricalBound] ∧
      intrinsicDistributionRoute.outputs = [.distributionConclusion] ∧
      explanatoryAssessmentRoute.outputs = [.finalConclusion] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateSelectionSetup =
        some ([], .selectionSetup) ∧
      argument.stepRule? .stateConditioning =
        some ([], .conditioning) ∧
      argument.stepRule? .stateSystemCriterion =
        some ([], .systemCriterion) ∧
      argument.stepRule? .stateCollapseSetup =
        some ([], .collapseSetup) ∧
      argument.stepRule? .supplyNonlinearCalculation =
        some ([], .nonlinearCalculation) ∧
      argument.stepRule? .statePerturbationDistribution =
        some ([], .perturbationDistribution) ∧
      argument.stepRule? .supplyMaximumCalculation =
        some ([], .maximumCalculation) ∧
      argument.stepRule? .supplyLinearCalculation =
        some ([], .linearCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateRedshiftSetup =
        some ([], .redshiftSetup) ∧
      argument.stepRule? .supplyRedshiftCalculation =
        some ([], .redshiftCalculation) ∧
      argument.stepRule? .supplyNumericalEvaluation =
        some ([], .numericalEvaluation) ∧
      argument.stepRule? .stateIntrinsicAssumption =
        some ([], .intrinsicAssumption) ∧
      argument.stepRule? .stateExpectationBridge =
        some ([], .expectationBridge) ∧
      argument.stepRule? .supplyBenefitCalculation =
        some ([], .benefitCalculation) ∧
      argument.stepRule? .stateFailureInputs =
        some ([], .failureInputs) ∧
      argument.stepRule? .stateScope =
        some ([], .scope) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveSelectedBound =
        some ([.selectionSetup, .conditioning, .systemCriterion],
          .selectedBound) ∧
      argument.stepRule? .deriveNonlinearBound =
        some ([.collapseSetup, .nonlinearCalculation],
          .nonlinearBound) ∧
      argument.stepRule? .deriveAnthropicCap =
        some ([.nonlinearBound, .perturbationDistribution,
          .maximumCalculation], .anthropicCap) ∧
      argument.stepRule? .deriveLinearMismatch =
        some ([.nonlinearBound, .linearCalculation],
          .linearMismatch) ∧
      argument.stepRule? .deriveEmpiricalBound =
        some ([.redshiftSetup, .perturbationDistribution,
          .anthropicCap, .redshiftCalculation, .numericalEvaluation],
          .empiricalBound) ∧
      argument.stepRule? .deriveDistributionSetup =
        some ([.perturbationDistribution, .anthropicCap,
          .intrinsicAssumption], .distributionSetup) ∧
      argument.stepRule? .deriveExpectation =
        some ([.distributionSetup, .expectationBridge], .expectation) ∧
      argument.stepRule? .deriveDistributionConclusion =
        some ([.expectation, .benefitCalculation],
          .distributionConclusion) ∧
      argument.stepRule? .deriveExplanatoryFailure =
        some ([.distributionConclusion, .failureInputs],
          .explanatoryFailure) ∧
      argument.stepRule? .assembleQualifiedConclusion =
        some ([.selectedBound, .nonlinearBound, .linearMismatch,
          .empiricalBound, .distributionConclusion,
          .explanatoryFailure, .scope], .finalConclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveAnthropicCap =
        some ([.nonlinearBound, .perturbationDistribution,
          .maximumCalculation], .anthropicCap) ∧
      argument.stepRule? .deriveLinearMismatch =
        some ([.nonlinearBound, .linearCalculation],
          .linearMismatch) ∧
      argument.stepRule? .deriveEmpiricalBound =
        some ([.redshiftSetup, .perturbationDistribution,
          .anthropicCap, .redshiftCalculation, .numericalEvaluation],
          .empiricalBound) ∧
      argument.stepRule? .deriveDistributionSetup =
        some ([.perturbationDistribution, .anthropicCap,
          .intrinsicAssumption], .distributionSetup) ∧
      argument.stepRule? .deriveExplanatoryFailure =
        some ([.distributionConclusion, .failureInputs],
          .explanatoryFailure) ∧
      argument.stepRule? .assembleQualifiedConclusion =
        some ([.selectedBound, .nonlinearBound, .linearMismatch,
          .empiricalBound, .distributionConclusion,
          .explanatoryFailure, .scope], .finalConclusion) := by
  native_decide

theorem quasar_bound_route_requires_nonlinear_cap_conversion :
    maximumStrengthCapRoute.dependsOn = [.nonlinearSphericalCollapse] ∧
      quasarBoundRoute.dependsOn = [.maximumStrengthAnthropicCap] := by
  decide

theorem intrinsic_distribution_route_requires_anthropic_cap_conversion :
    intrinsicDistributionRoute.dependsOn =
      [.maximumStrengthAnthropicCap] := by
  decide

theorem collapse_bound_retains_imported_calculation :
    argument.ClaimReliesOnJustification
      .nonlinearBound .importedResult := by
  decide

theorem calculation_contracts_are_introduced_without_claimed_results :
    argument.stepRule? .supplyNonlinearCalculation =
        some ([], .nonlinearCalculation) ∧
      argument.stepRule? .supplyMaximumCalculation =
        some ([], .maximumCalculation) ∧
      argument.stepRule? .supplyLinearCalculation =
        some ([], .linearCalculation) ∧
      argument.stepRule? .supplyRedshiftCalculation =
        some ([], .redshiftCalculation) ∧
      argument.stepRule? .supplyNumericalEvaluation =
        some ([], .numericalEvaluation) ∧
      argument.stepRule? .stateExpectationBridge =
        some ([], .expectationBridge) ∧
      argument.stepRule? .supplyBenefitCalculation =
        some ([], .benefitCalculation) := by
  decide

theorem final_conclusion_consumes_distribution_and_benefit_result :
    argument.stepRule? .assembleQualifiedConclusion =
      some
        ([.selectedBound, .nonlinearBound, .linearMismatch,
          .empiricalBound, .distributionConclusion,
          .explanatoryFailure, .scope], .finalConclusion) := by
  decide

theorem near_bound_expectation_retains_author_qualification :
    argument.ClaimReliesOnJustification
      .expectation .authorExpectation := by
  decide

theorem explanatory_failure_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .explanatoryFailure .interpretiveInference := by
  decide

theorem final_conclusion_retains_open_scope :
    argument.ClaimReliesOnJustification
      .finalConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.Weinberg1987
