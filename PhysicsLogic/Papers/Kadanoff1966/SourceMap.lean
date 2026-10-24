import PhysicsLogic.Logic.Route

/-!
# Kadanoff 1966 Source Map

This auxiliary module records paper order, provenance, and epistemic status.
The physical semantics are in `PhysicsLogic.Papers.Kadanoff1966`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kadanoff1966

open PhysicsLogic.Logic

inductive Atom where
  | cellModelSetup
  | cellVariableSetup
  | cellVariableCalculation
  | establishedCellVariableConstruction
  | cellTransformationCalculation
  | establishedCellScaling
  | homogeneityCalculation
  | singularFreeEnergyHomogeneous
  | aboveLogarithmicSpecificHeat
  | logarithmicSpecificHeatCalculation
  | logarithmicRegularCompensation
  | conditionalModifiedHomogeneity
  | conditionalTwoSidedLogAmplitudeEquality
  | correlationCalculation
  | correlationHomogeneous
  | coherenceLengthScaling
  | exponentCalculation
  | directExponentRelations
  | effectiveCouplingRegularity
  | tentativeRegularityCalculation
  | tentativeAboveBelowEqualities
deriving DecidableEq, Repr

inductive ClaimId where
  | setup
  | cellVariableSetup
  | cellVariableCalculation
  | cellVariableConstruction
  | transformation
  | scaling
  | homogeneityCalculation
  | freeEnergyHomogeneity
  | aboveLogSetup
  | logarithmicCalculation
  | logarithmicCompensation
  | modifiedHomogeneityContinuation
  | logAmplitudeEquality
  | correlationCalculation
  | correlationHomogeneity
  | coherenceScaling
  | exponentCalculation
  | exponentRelations
  | couplingRegularity
  | tentativeCalculation
  | tentativeEqualities
deriving DecidableEq, Repr

inductive StepId where
  | stateCellSetup
  | stateCellVariableSetup
  | supplyCellVariableConstructionCalculation
  | deriveCellVariableConstruction
  | supplyTransformationCalculation
  | establishScaling
  | supplyHomogeneityCalculation
  | deriveFreeEnergyHomogeneity
  | stateAboveLogarithmicSpecificHeat
  | supplyLogarithmicSpecificHeatCalculation
  | deriveLogarithmicCompensation
  | deriveModifiedHomogeneityContinuation
  | deriveTwoSidedLogAmplitudeEquality
  | supplyCorrelationCalculation
  | deriveCorrelationHomogeneity
  | deriveCoherenceScaling
  | supplyExponentCalculation
  | deriveExponentRelations
  | assumeCouplingRegularity
  | supplyTentativeRegularityCalculation
  | deriveTentativeEqualities
deriving DecidableEq, Repr

inductive RouteId where
  | cellConstruction
  | scalingTransformation
  | freeEnergyHomogeneity
  | logarithmicSpecificHeat
  | correlationAndExponents
  | tentativeRegularity
deriving DecidableEq, Repr

inductive RouteKind where
  | approximateCellReduction
  | controlledScalingComparison
  | singularFreeEnergyComparison
  | logarithmicSpecificHeatBranch
  | longDistanceCorrelationScaling
  | qualifiedRegularityExtension
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "L. P. Kadanoff, Scaling Laws for Ising Models Near Tc, Physics Physique Fizika 2 (1966) 263-272"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal p. " ++ toString number ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .setup .cellModelSetup .setupPremise
      [page 264 "cells are large microscopically but smaller than the coherence length; equations (2)-(7) give the two-valued cell variable and nearest-neighbor closure"],
    paperClaim .cellVariableSetup .cellVariableSetup .setupPremise
      [page 264 "select reduced temperature, weak magnetic field, cell site count, and the aligned-cell description in equations (1)-(5)"],
    paperClaim .cellVariableCalculation .cellVariableCalculation .intermediate
      [page 264 "calculate the two-valued cell-spin sum, cell-average relation, and magnetic exponent in equations (4)-(6), retaining their displayed value formulas" .reconstructedStep,
       page 265 "construct the nearest-neighbor effective Ising model and retain the displayed equation-(7)-(11) neighbor, free-energy, effective-field, and correlation formulas" .reconstructedStep],
    paperClaim .cellVariableConstruction .establishedCellVariableConstruction
      .mainConclusion
      [page 265 "retain the effective Ising cell description, the equation-(4)-(11) value formula bundle, free-energy decomposition, and long-distance correlation replacement"],
    paperClaim .transformation .cellTransformationCalculation .intermediate
      [page 265 "use the established cell construction to supply the controlled scaling comparison" .reconstructedStep],
    paperClaim .scaling .establishedCellScaling .intermediate
      [page 265 "the transformed parameters remain near criticality and retain correlations over many cells" .reconstructedStep],
    paperClaim .homogeneityCalculation .homogeneityCalculation .intermediate
      [page 266 "compare singular terms in equation (10) and retain the displayed power-law formulas (12a), (13), and (14a)-(14b)" .reconstructedStep,
       page 267 "retain the singular-free-energy scaling, cell-average scaling, and Widom forms in equations (16)-(18)" .reconstructedStep],
    paperClaim .freeEnergyHomogeneity .singularFreeEnergyHomogeneous
      .mainConclusion
      [page 267 "equations (16)-(18) derive Widom homogeneity from the cell model while the calculation retains their value formulas"],
    paperClaim .aboveLogSetup .aboveLogarithmicSpecificHeat .setupPremise
      [page 267 "equations (12b) and (19) select the above-critical logarithmic specific-heat branch"],
    paperClaim .logarithmicCalculation .logarithmicSpecificHeatCalculation
      .intermediate
      [page 266 "retain the one-sided equation-(12b) formula and conditional equation-(12c) formula" .reconstructedStep,
       page 267 "retain equations (19)-(21) as one-sided and two-sided logarithmic formula bundles" .reconstructedStep],
    paperClaim .logarithmicCompensation .logarithmicRegularCompensation
      .mainConclusion
      [page 267 "equation (20) cancels the extra log-L term with a regular cell contribution"],
    paperClaim .modifiedHomogeneityContinuation .conditionalModifiedHomogeneity
      .mainConclusion
      [page 267 "when the below-critical exponent is positive, the homogeneity analysis continues with a logarithmic correction"],
    paperClaim .logAmplitudeEquality .conditionalTwoSidedLogAmplitudeEquality
      .mainConclusion
      [page 267 "when both specific-heat branches are logarithmic, equation (21) gives A = A'"],
    paperClaim .correlationCalculation .correlationCalculation .intermediate
      [page 265 "retain the original and transformed near-critical parameters and long-distance window inherited from equation (11)" .reconstructedStep,
       page 268 "retain equations (27)-(28) as scoped value-level correlation formulas" .reconstructedStep,
       page 269 "retain (29) and (31); record the printed field power (30) separately and audit it against an explicit length-covariance premise" .reconstructedStep],
    paperClaim .correlationHomogeneity .correlationHomogeneous
      .mainConclusion
      [page 269 "equations (28) and (31) give scoped homogeneous and critical correlation scaling"],
    paperClaim .coherenceScaling .coherenceLengthScaling .mainConclusion
      [page 269 "equation (29) identifies zero-field coherence-length exponents; the separately audited printed equation (30) is not used to obtain (32)"],
    paperClaim .exponentCalculation .exponentCalculation .intermediate
      [page 268 "retain fixed nonzero magnetization, average-spin, free-energy-derivative, and susceptibility normalizations in (22)-(23), exponent definitions (24), and direct relations (25)-(26)" .reconstructedStep,
       page 269 "retain the final anomalous-dimension relation (32)" .reconstructedStep],
    paperClaim .exponentRelations .directExponentRelations .mainConclusion
      [page 269 "six experimental exponent relations are direct consequences of the model"],
    paperClaim .couplingRegularity .effectiveCouplingRegularity .setupPremise
      [page 265 "regularity of the effective coupling K is asserted with less confidence"],
    paperClaim .tentativeCalculation .tentativeRegularityCalculation
      .intermediate
      [page 267 "regularity of K is used to infer and retain the value equality in equation (15)" .reconstructedStep],
    paperClaim .tentativeEqualities .tentativeAboveBelowEqualities
      .intermediate
      [page 269 "v = v' and its consequences are explicitly described as more tenuous"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateCellSetup, premises := [], conclusion := .setup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateCellVariableSetup, premises := [],
      conclusion := .cellVariableSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyCellVariableConstructionCalculation,
      premises := [],
      conclusion := .cellVariableCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCellVariableConstruction,
      premises := [.cellVariableSetup, .cellVariableCalculation],
      conclusion := .cellVariableConstruction,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyTransformationCalculation, premises := [],
      conclusion := .transformation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishScaling,
      premises := [.cellVariableConstruction, .transformation],
      conclusion := .scaling, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyHomogeneityCalculation, premises := [],
      conclusion := .homogeneityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFreeEnergyHomogeneity,
      premises := [.scaling, .homogeneityCalculation],
      conclusion := .freeEnergyHomogeneity,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateAboveLogarithmicSpecificHeat, premises := [],
      conclusion := .aboveLogSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyLogarithmicSpecificHeatCalculation, premises := [],
      conclusion := .logarithmicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLogarithmicCompensation,
      premises := [.cellVariableConstruction, .aboveLogSetup,
        .logarithmicCalculation],
      conclusion := .logarithmicCompensation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveModifiedHomogeneityContinuation,
      premises := [.cellVariableConstruction, .aboveLogSetup,
        .logarithmicCalculation],
      conclusion := .modifiedHomogeneityContinuation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveTwoSidedLogAmplitudeEquality,
      premises := [.cellVariableConstruction, .aboveLogSetup,
        .logarithmicCalculation],
      conclusion := .logAmplitudeEquality,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyCorrelationCalculation, premises := [],
      conclusion := .correlationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCorrelationHomogeneity,
      premises := [.scaling, .correlationCalculation],
      conclusion := .correlationHomogeneity,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveCoherenceScaling,
      premises := [.scaling, .correlationCalculation],
      conclusion := .coherenceScaling,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyExponentCalculation,
      premises := [],
      conclusion := .exponentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExponentRelations,
      premises := [.freeEnergyHomogeneity, .correlationHomogeneity,
        .coherenceScaling, .exponentCalculation],
      conclusion := .exponentRelations,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .assumeCouplingRegularity, premises := [],
      conclusion := .couplingRegularity, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyTentativeRegularityCalculation,
      premises := [],
      conclusion := .tentativeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTentativeEqualities,
      premises := [.couplingRegularity, .tentativeCalculation],
      conclusion := .tentativeEqualities,
      inference := .logicalComposition,
      justification := .authorExpectation }
  ]

def stepSources : StepId → List SourceRef
  | .stateCellSetup => [page 264 "state the cell assumptions" .reconstructedStep]
  | .stateCellVariableSetup => [page 264 "equations (1)-(5)" .reconstructedStep]
  | .supplyCellVariableConstructionCalculation =>
      [page 264 "retain the displayed equations (4)-(6)" .reconstructedStep,
       page 265 "retain the displayed equations (7)-(11)" .reconstructedStep]
  | .deriveCellVariableConstruction =>
      [page 265 "effective Ising cell model synthesis" .reconstructedStep]
  | .supplyTransformationCalculation => [page 265 "controlled scaling comparison after equations (10)-(11)" .reconstructedStep]
  | .establishScaling => [page 265 "retain the critical long-range regime" .reconstructedStep]
  | .supplyHomogeneityCalculation =>
      [page 266 "retain equations (12a), (13), and (14a)-(14b) as value formulas" .reconstructedStep,
       page 267 "retain equations (16)-(18) as value formulas" .reconstructedStep]
  | .deriveFreeEnergyHomogeneity => [page 267 "obtain the named homogeneity output from the equation-(12a)-(18) bundle" .reconstructedStep]
  | .stateAboveLogarithmicSpecificHeat =>
      [page 267 "select the equation-(12b) logarithmic branch" .reconstructedStep]
  | .supplyLogarithmicSpecificHeatCalculation =>
      [page 266 "retain equations (12b)-(12c) under their distinct logarithmic branches" .reconstructedStep,
       page 267 "supply the value-level equations-(19)-(21) branch calculation" .reconstructedStep]
  | .deriveLogarithmicCompensation =>
      [page 267 "retain the regular compensation in equation (20)" .reconstructedStep]
  | .deriveModifiedHomogeneityContinuation =>
      [page 267 "retain the positive-below-exponent continuation" .reconstructedStep]
  | .deriveTwoSidedLogAmplitudeEquality =>
      [page 267 "retain the two-sided logarithmic amplitude equality" .reconstructedStep]
  | .supplyCorrelationCalculation =>
      [page 268 "retain equations (27)-(28) as value formulas" .reconstructedStep,
       page 269 "retain equations (29)-(31) as value formulas" .reconstructedStep]
  | .deriveCorrelationHomogeneity => [page 269 "obtain the named equation-(28) output from the retained formula bundle" .reconstructedStep]
  | .deriveCoherenceScaling => [page 269 "obtain the named equations-(29)-(30) output from the retained formula bundle" .reconstructedStep]
  | .supplyExponentCalculation =>
      [page 268 "retain fixed nonzero temperature-and-field-independent normalization factors in equations (22)-(23) and the value formulas (24)-(26)" .reconstructedStep,
       page 269 "retain equation (32) as a value formula" .reconstructedStep]
  | .deriveExponentRelations => [page 269 "collect the direct experimental relations from the retained formula bundle" .reconstructedStep]
  | .assumeCouplingRegularity => [page 265 "make the less-confident regularity assumption" .reconstructedStep]
  | .supplyTentativeRegularityCalculation => [page 267 "derive and retain the value equality in equation (15)" .reconstructedStep]
  | .deriveTentativeEqualities => [page 269 "retain the more doubtful equalities" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def cellRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cellConstruction, kind := .approximateCellReduction,
    dependsOn := [],
    steps := [.stateCellSetup, .stateCellVariableSetup,
      .supplyCellVariableConstructionCalculation, .deriveCellVariableConstruction],
    outputs := [.setup, .cellVariableConstruction] }

def scalingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scalingTransformation, kind := .controlledScalingComparison,
    dependsOn := [.cellConstruction],
    steps := [.supplyTransformationCalculation, .establishScaling],
    outputs := [.scaling] }

def homogeneityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .freeEnergyHomogeneity, kind := .singularFreeEnergyComparison,
    dependsOn := [.scalingTransformation],
    steps := [.supplyHomogeneityCalculation, .deriveFreeEnergyHomogeneity],
    outputs := [.freeEnergyHomogeneity] }

def logarithmicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .logarithmicSpecificHeat, kind := .logarithmicSpecificHeatBranch,
    dependsOn := [.cellConstruction],
    steps := [.stateAboveLogarithmicSpecificHeat,
      .supplyLogarithmicSpecificHeatCalculation,
      .deriveLogarithmicCompensation,
      .deriveModifiedHomogeneityContinuation,
      .deriveTwoSidedLogAmplitudeEquality],
    outputs := [.logarithmicCompensation,
      .modifiedHomogeneityContinuation, .logAmplitudeEquality] }

def correlationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correlationAndExponents, kind := .longDistanceCorrelationScaling,
    dependsOn := [.scalingTransformation, .freeEnergyHomogeneity],
    steps := [.supplyCorrelationCalculation, .deriveCorrelationHomogeneity,
      .deriveCoherenceScaling, .supplyExponentCalculation,
      .deriveExponentRelations],
    outputs := [.correlationHomogeneity, .coherenceScaling,
      .exponentRelations] }

def tentativeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .tentativeRegularity, kind := .qualifiedRegularityExtension,
    dependsOn := [],
    steps := [.assumeCouplingRegularity, .supplyTentativeRegularityCalculation,
      .deriveTentativeEqualities],
    outputs := [.tentativeEqualities] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [cellRoute, scalingRoute, homogeneityRoute, logarithmicRoute,
    correlationRoute, tentativeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kadanoff's 1966 cell-scaling argument",
    sources := [originalPaper "complete article, pp. 263-272" .directStatement],
    claims := claims, steps := steps, mainConclusion := .exponentRelations }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    cellRoute.dependsOn = [] ∧
      scalingRoute.dependsOn = [.cellConstruction] ∧
      homogeneityRoute.dependsOn = [.scalingTransformation] ∧
      logarithmicRoute.dependsOn = [.cellConstruction] ∧
      correlationRoute.dependsOn =
        [.scalingTransformation, .freeEnergyHomogeneity] ∧
      tentativeRoute.dependsOn = [] := by
  native_decide

theorem local_setups_and_scope_are_independent_hypotheses :
    argument.stepRule? .stateCellSetup =
        some ([], .setup) ∧
      argument.stepRule? .stateCellVariableSetup =
        some ([], .cellVariableSetup) ∧
      argument.stepRule? .stateAboveLogarithmicSpecificHeat =
        some ([], .aboveLogSetup) ∧
      argument.stepRule? .assumeCouplingRegularity =
        some ([], .couplingRegularity) := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyCellVariableConstructionCalculation =
        some ([], .cellVariableCalculation) ∧
      argument.stepRule? .supplyTransformationCalculation =
        some ([], .transformation) ∧
      argument.stepRule? .supplyHomogeneityCalculation =
        some ([], .homogeneityCalculation) ∧
      argument.stepRule? .supplyLogarithmicSpecificHeatCalculation =
        some ([], .logarithmicCalculation) ∧
      argument.stepRule? .supplyCorrelationCalculation =
        some ([], .correlationCalculation) ∧
      argument.stepRule? .supplyExponentCalculation =
        some ([], .exponentCalculation) ∧
      argument.stepRule? .supplyTentativeRegularityCalculation =
        some ([], .tentativeCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveCellVariableConstruction =
        some
          ([.cellVariableSetup, .cellVariableCalculation],
            .cellVariableConstruction) ∧
      argument.stepRule? .establishScaling =
        some
          ([.cellVariableConstruction, .transformation],
            .scaling) ∧
      argument.stepRule? .deriveFreeEnergyHomogeneity =
        some
          ([.scaling, .homogeneityCalculation],
            .freeEnergyHomogeneity) ∧
      argument.stepRule? .deriveLogarithmicCompensation =
        some
          ([.cellVariableConstruction, .aboveLogSetup,
            .logarithmicCalculation], .logarithmicCompensation) ∧
      argument.stepRule? .deriveModifiedHomogeneityContinuation =
        some
          ([.cellVariableConstruction, .aboveLogSetup,
            .logarithmicCalculation], .modifiedHomogeneityContinuation) ∧
      argument.stepRule? .deriveTwoSidedLogAmplitudeEquality =
        some
          ([.cellVariableConstruction, .aboveLogSetup,
            .logarithmicCalculation], .logAmplitudeEquality) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveCorrelationHomogeneity =
        some
          ([.scaling, .correlationCalculation],
            .correlationHomogeneity) ∧
      argument.stepRule? .deriveCoherenceScaling =
        some
          ([.scaling, .correlationCalculation],
            .coherenceScaling) ∧
      argument.stepRule? .deriveExponentRelations =
        some
          ([.freeEnergyHomogeneity, .correlationHomogeneity,
            .coherenceScaling, .exponentCalculation],
            .exponentRelations) ∧
      argument.stepRule? .deriveTentativeEqualities =
        some
          ([.couplingRegularity, .tentativeCalculation],
            .tentativeEqualities) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveCellVariableConstruction =
        some
          ([.cellVariableSetup, .cellVariableCalculation],
            .cellVariableConstruction) ∧
      argument.stepRule? .establishScaling =
        some
          ([.cellVariableConstruction, .transformation],
            .scaling) ∧
      argument.stepRule? .deriveFreeEnergyHomogeneity =
        some
          ([.scaling, .homogeneityCalculation],
            .freeEnergyHomogeneity) ∧
      argument.stepRule? .deriveLogarithmicCompensation =
        some
          ([.cellVariableConstruction, .aboveLogSetup,
            .logarithmicCalculation], .logarithmicCompensation) ∧
      argument.stepRule? .deriveModifiedHomogeneityContinuation =
        some
          ([.cellVariableConstruction, .aboveLogSetup,
            .logarithmicCalculation], .modifiedHomogeneityContinuation) ∧
      argument.stepRule? .deriveTwoSidedLogAmplitudeEquality =
        some
          ([.cellVariableConstruction, .aboveLogSetup,
            .logarithmicCalculation], .logAmplitudeEquality) ∧
      argument.stepRule? .deriveCorrelationHomogeneity =
        some
          ([.scaling, .correlationCalculation],
            .correlationHomogeneity) ∧
      argument.stepRule? .deriveCoherenceScaling =
        some
          ([.scaling, .correlationCalculation],
            .coherenceScaling) ∧
      argument.stepRule? .deriveExponentRelations =
        some
          ([.freeEnergyHomogeneity, .correlationHomogeneity,
            .coherenceScaling, .exponentCalculation],
            .exponentRelations) ∧
      argument.stepRule? .deriveTentativeEqualities =
        some
          ([.couplingRegularity, .tentativeCalculation],
            .tentativeEqualities) := by
  native_decide

theorem logarithmic_branch_keeps_compensation_and_case_outputs_separate :
    argument.ClaimReliesOnStep
        .logarithmicCompensation .deriveCellVariableConstruction ∧
      argument.ClaimReliesOnStep
        .modifiedHomogeneityContinuation .stateAboveLogarithmicSpecificHeat ∧
      argument.ClaimReliesOnStep
        .logAmplitudeEquality .stateAboveLogarithmicSpecificHeat ∧
      argument.ClaimIndependentOfStep
        .logAmplitudeEquality .assumeCouplingRegularity := by
  native_decide

theorem logarithmic_branch_retains_case_assumption_status :
    argument.ClaimReliesOnJustification
        .logarithmicCompensation .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .modifiedHomogeneityContinuation .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .logAmplitudeEquality .physicalPrinciple := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .scaling .deriveCellVariableConstruction ∧
      argument.ClaimReliesOnStep
        .freeEnergyHomogeneity .establishScaling ∧
      argument.ClaimReliesOnStep
        .logarithmicCompensation .deriveCellVariableConstruction ∧
      argument.ClaimReliesOnStep
        .modifiedHomogeneityContinuation .deriveCellVariableConstruction ∧
      argument.ClaimReliesOnStep
        .logAmplitudeEquality .deriveCellVariableConstruction ∧
      argument.ClaimReliesOnStep
        .correlationHomogeneity .establishScaling ∧
      argument.ClaimReliesOnStep
        .coherenceScaling .establishScaling ∧
      argument.ClaimReliesOnStep
        .exponentRelations .deriveFreeEnergyHomogeneity ∧
      argument.ClaimReliesOnStep
        .exponentRelations .deriveCorrelationHomogeneity ∧
      argument.ClaimReliesOnStep
        .exponentRelations .deriveCoherenceScaling ∧
      argument.ClaimReliesOnStep
        .exponentRelations .establishScaling := by
  native_decide

theorem cell_model_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .scaling .controlledApproximation := by decide

theorem tentative_equalities_retain_author_expectation :
    argument.ClaimReliesOnJustification
      .tentativeEqualities .authorExpectation := by decide

end PhysicsLogic.Papers.Kadanoff1966
