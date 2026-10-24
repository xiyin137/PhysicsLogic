import PhysicsLogic.Logic.Route

/-!
# Friedmann 1922 Source Map

Auxiliary provenance and route order for the original paper. This graph
records source-local claims and their dependencies; it does not replace the
proposition-valued cosmological semantics in `Friedmann1922.lean`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Friedmann1922

open PhysicsLogic.Logic

inductive Atom where
  | physicalCurvatureAssumptions
  | orthogonalTimeCalculationChoice
  | relativisticCurvatureSetup
  | branchSplitCalculation
  | establishedBranchSplit
  | stationaryClassificationCalculation
  | establishedStationaryClassification
  | nonstationaryMassSetup
  | nonstationaryReductionCalculation
  | equationsFourThroughSixRadiusEvolutionFormula
  | establishedNonstationaryReduction
  | rootClassificationCalculation
  | establishedRootClassification
  | monotoneWorldCalculation
  | expansionInterpretationCalculation
  | establishedMonotoneWorldAssessment
  | periodicWorldCalculation
  | establishedPeriodicWorldAssessment
  | periodicTemporalInterpretationCalculation
  | periodicTemporalInterpretation
  | orthogonalityQualification
  | actualWorldUnderdetermined
  | cosmologicalParameterUndetermined
  | possibleWorldChoiceGuidance
  | possibleParameterGuidance
  | illustrativeParameterChoice
  | illustrativePeriodCalculation
  | illustrativePeriodQualification
  | illustrativePeriodNotMeasurement
  | epistemicScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | physicalAssumptions
  | orthogonalTimeChoice
  | curvatureSetup
  | splitCalculation
  | splitResult
  | stationaryCalculation
  | stationaryResult
  | massSetup
  | nonstationaryCalculation
  | radiusEvolutionFormula
  | nonstationaryResult
  | rootCalculation
  | rootResult
  | monotoneCalculation
  | expansionInterpretation
  | monotoneResult
  | periodicCalculation
  | periodicResult
  | periodicTemporalCalculation
  | periodicTemporalResult
  | orthogonalityScope
  | worldUnderdetermination
  | parameterUnderdetermination
  | worldChoiceGuidance
  | parameterGuidance
  | periodInputs
  | periodCalculation
  | periodQualification
  | periodIllustration
  | qualifiedScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | statePhysicalAssumptions
  | adoptOrthogonalTimeChoice
  | assembleCurvatureSetup
  | supplyBranchSplitCalculation
  | deriveBranchSplit
  | supplyStationaryCalculation
  | deriveStationaryClassification
  | stateNonstationaryMassSetup
  | supplyNonstationaryCalculation
  | deriveRadiusEvolutionFormula
  | deriveNonstationaryReduction
  | supplyRootCalculation
  | deriveRootClassification
  | supplyMonotoneCalculation
  | supplyExpansionInterpretation
  | deriveMonotoneWorldAssessment
  | supplyPeriodicCalculation
  | derivePeriodicWorldAssessment
  | supplyPeriodicTemporalInterpretation
  | derivePeriodicTemporalInterpretation
  | retainOrthogonalityQualification
  | retainWorldUnderdetermination
  | retainParameterUnderdetermination
  | retainWorldChoiceGuidance
  | retainParameterGuidance
  | statePeriodIllustrationInputs
  | supplyPeriodCalculation
  | retainPeriodQualification
  | retainPeriodIllustration
  | assembleQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | variableRadiusSetup
  | stationaryNonstationarySplit
  | stationaryClassification
  | nonstationaryReduction
  | rootClassification
  | monotoneWorldAssessment
  | periodicWorldAssessment
  | periodicTemporalInterpretation
  | epistemicScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | homogeneousCurvatureAnsatz
  | mixedEquationBranchSplit
  | stationarySpecialCases
  | nonstationaryFieldEquationReduction
  | parameterAndRootClassification
  | monotoneCreationAndExpansion
  | periodicWorldDynamics
  | periodicTemporalViewpoints
  | underdeterminationAndIllustrationScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. Friedmann, Uber die Krummung des Raumes, Zeitschrift fur Physik 10 (1922), 377-386"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ page) description relation

def equation
    (label page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("equation " ++ label ++ ", journal page " ++ page)
      description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .physicalAssumptions .physicalCurvatureAssumptions
      .setupPremise
      [journalPage "377-379"
        "select the field equations with cosmological term, incoherent relatively resting matter, and homogeneous spatial curvature with time-dependent radius"],
    paperClaim .orthogonalTimeChoice .orthogonalTimeCalculationChoice
      .setupPremise
      [journalPage "379"
        "choose time orthogonal to space solely as a calculation simplification"],
    paperClaim .curvatureSetup .relativisticCurvatureSetup .intermediate
      [journalPage "377-379"
        "assemble the variable-radius cosmological ansatz"
        .reconstructedStep],

    paperClaim .splitCalculation .branchSplitCalculation .intermediate
      [journalPage "380"
        "calculate the zero-radius-derivative and nonzero-radius-derivative branches from the mixed field equations"
        .reconstructedStep],
    paperClaim .splitResult .establishedBranchSplit .mainConclusion
      [journalPage "380"
        "establish the stationary and nonstationary branches"],

    paperClaim .stationaryCalculation .stationaryClassificationCalculation
      .intermediate
      [journalPage "380-381"
        "integrate the stationary lapse cases and calculate their matter relations"
        .reconstructedStep],
    paperClaim .stationaryResult .establishedStationaryClassification
      .mainConclusion
      [journalPage "381"
        "classify the stationary worlds as the Einstein cylinder with its matter-radius relation or the matter-free de Sitter sphere"],

    paperClaim .massSetup .nonstationaryMassSetup .setupPremise
      [journalPage "382"
        "take the total spatial mass to be positive"],
    paperClaim .nonstationaryCalculation .nonstationaryReductionCalculation
      .intermediate
      [journalPage "381-382"
        "normalize the nonstationary lapse and derive the radius, density, and total-mass relations; equation (9) and positive total mass then yield positive integration parameter"
        .reconstructedStep,
       equation "(4)-(9)" "381-382"
        "integrate the radius equation and calculate rho = 3A/(kappa R^3) and A = kappa M/(6 pi^2)"],
    paperClaim .radiusEvolutionFormula
      .equationsFourThroughSixRadiusEvolutionFormula .intermediate
      [equation "(4)-(6)" "381"
        "retain the two radius-derivative equations and the first-integral radius-evolution formula at every represented curvature-radius point"],
    paperClaim .nonstationaryResult .establishedNonstationaryReduction
      .mainConclusion
      [journalPage "381-382"
        "establish the nonstationary radius-evolution and mass-density reduction"
        .reconstructedStep],

    paperClaim .rootCalculation .rootClassificationCalculation .intermediate
      [journalPage "382-384"
        "analyze the cubic turning-point equation for negative, subcritical positive, and supercritical cosmological parameter"
        .reconstructedStep,
       equation "(10)" "382"
        "classify positive roots and their dependence on the cosmological and mass parameters"],
    paperClaim .rootResult .establishedRootClassification .mainConclusion
      [journalPage "383-385"
        "retain the one-root, two-root, and no-root regimes, forbidden initial-radius intervals, and the chosen increasing time orientation"],

    paperClaim .monotoneCalculation .monotoneWorldCalculation .intermediate
      [journalPage "383-384"
        "calculate the first- and second-kind monotone branches and their distinct creation-radius and duration behavior"
        .reconstructedStep,
       equation "(11)-(13)" "383-384"
        "calculate the two monotone histories and their creation-time integrals"],
    paperClaim .expansionInterpretation
      .expansionInterpretationCalculation .intermediate
      [journalPage "383-384"
        "reconstruct increasing homogeneous curvature radius as homogeneous cosmic expansion without attributing later terminology to Friedmann"
        .reconstructedStep],
    paperClaim .monotoneResult .establishedMonotoneWorldAssessment
      .mainConclusion
      [journalPage "383-384"
        "establish distinct first- and second-kind monotone worlds, their creation scope, and one selected increasing homogeneous history"],

    paperClaim .periodicCalculation .periodicWorldCalculation .intermediate
      [journalPage "385"
        "calculate the periodic branch, its radius amplitude, world period, critical divergence, and small-parameter approximation"
        .reconstructedStep,
       equation "(14)-(15)" "385"
        "give the exact period integral and the small-parameter approximation"],
    paperClaim .periodicResult .establishedPeriodicWorldAssessment
      .mainConclusion
      [journalPage "385"
        "establish the periodic world and its parameter-dependent period behavior"],

    paperClaim .periodicTemporalCalculation
      .periodicTemporalInterpretationCalculation .intermediate
      [journalPage "385"
        "state the two temporal readings of the established periodic world"],
    paperClaim .periodicTemporalResult .periodicTemporalInterpretation
      .mainConclusion
      [journalPage "385"
        "retain period identification with finite existence and unbounded time with genuine curvature recurrence as conditional siblings"],

    paperClaim .orthogonalityScope .orthogonalityQualification .intermediate
      [journalPage "379"
        "deny a physical or philosophical justification for orthogonal time"],
    paperClaim .worldUnderdetermination .actualWorldUnderdetermined
      .intermediate
      [journalPage "385-386"
        "state that available knowledge cannot decide which world describes actuality"],
    paperClaim .parameterUnderdetermination
      .cosmologicalParameterUndetermined .intermediate
      [journalPage "386"
        "leave the cosmological parameter undetermined"],
    paperClaim .worldChoiceGuidance .possibleWorldChoiceGuidance
      .intermediate
      [journalPage "386"
        "suggest that causality and centrifugal-force questions may illuminate world selection"],
    paperClaim .parameterGuidance .possibleParameterGuidance .intermediate
      [journalPage "386"
        "suggest that electrodynamic considerations may determine the cosmological parameter"],
    paperClaim .periodInputs .illustrativeParameterChoice .setupPremise
      [journalPage "386"
        "choose zero cosmological parameter and the stated illustrative total mass"],
    paperClaim .periodCalculation .illustrativePeriodCalculation
      .intermediate
      [journalPage "386"
        "calculate the illustrative period from the selected zero cosmological parameter and total mass"
        .reconstructedStep],
    paperClaim .periodQualification .illustrativePeriodQualification
      .intermediate
      [journalPage "386"
        "state that the numerical period has only illustrative significance and is not an empirical determination"],
    paperClaim .periodIllustration .illustrativePeriodNotMeasurement
      .intermediate
      [journalPage "386"
        "give a world period of order ten billion years only as an illustration"],
    paperClaim .qualifiedScope .epistemicScope .mainConclusion
      [journalPage "379 and 385-386"
        "combine the calculational, unresolved, expected-guidance, and illustrative qualifications"
        .reconstructedStep],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble all stationary, nonstationary, monotone, periodic, temporal, and epistemic results"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePhysicalAssumptions, premises := [],
      conclusion := .physicalAssumptions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .adoptOrthogonalTimeChoice, premises := [],
      conclusion := .orthogonalTimeChoice, inference := .approximation,
      justification := .controlledApproximation },
    { id := .assembleCurvatureSetup,
      premises := [.physicalAssumptions, .orthogonalTimeChoice],
      conclusion := .curvatureSetup, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyBranchSplitCalculation, premises := [],
      conclusion := .splitCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBranchSplit,
      premises := [.curvatureSetup, .splitCalculation],
      conclusion := .splitResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyStationaryCalculation, premises := [],
      conclusion := .stationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStationaryClassification,
      premises := [.splitResult, .stationaryCalculation],
      conclusion := .stationaryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateNonstationaryMassSetup, premises := [],
      conclusion := .massSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNonstationaryCalculation, premises := [],
      conclusion := .nonstationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRadiusEvolutionFormula,
      premises := [.splitResult, .massSetup, .nonstationaryCalculation],
      conclusion := .radiusEvolutionFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveNonstationaryReduction,
      premises := [.splitResult, .massSetup, .nonstationaryCalculation,
        .radiusEvolutionFormula],
      conclusion := .nonstationaryResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyRootCalculation, premises := [],
      conclusion := .rootCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRootClassification,
      premises := [.nonstationaryResult, .rootCalculation],
      conclusion := .rootResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyMonotoneCalculation, premises := [],
      conclusion := .monotoneCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyExpansionInterpretation, premises := [],
      conclusion := .expansionInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveMonotoneWorldAssessment,
      premises := [.rootResult, .monotoneCalculation,
        .expansionInterpretation],
      conclusion := .monotoneResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyPeriodicCalculation, premises := [],
      conclusion := .periodicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePeriodicWorldAssessment,
      premises := [.rootResult, .periodicCalculation],
      conclusion := .periodicResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyPeriodicTemporalInterpretation, premises := [],
      conclusion := .periodicTemporalCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .derivePeriodicTemporalInterpretation,
      premises := [.periodicResult, .periodicTemporalCalculation],
      conclusion := .periodicTemporalResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .retainOrthogonalityQualification, premises := [],
      conclusion := .orthogonalityScope, inference := .obstruction,
      justification := .openObligation },
    { id := .retainWorldUnderdetermination, premises := [],
      conclusion := .worldUnderdetermination, inference := .obstruction,
      justification := .openObligation },
    { id := .retainParameterUnderdetermination, premises := [],
      conclusion := .parameterUnderdetermination,
      inference := .obstruction, justification := .openObligation },
    { id := .retainWorldChoiceGuidance, premises := [],
      conclusion := .worldChoiceGuidance, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .retainParameterGuidance, premises := [],
      conclusion := .parameterGuidance, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .statePeriodIllustrationInputs, premises := [],
      conclusion := .periodInputs, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyPeriodCalculation, premises := [],
      conclusion := .periodCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainPeriodQualification, premises := [],
      conclusion := .periodQualification, inference := .obstruction,
      justification := .controlledApproximation },
    { id := .retainPeriodIllustration,
      premises := [.periodInputs, .periodCalculation,
        .periodQualification],
      conclusion := .periodIllustration, inference := .approximation,
      justification := .controlledApproximation },
    { id := .assembleQualifiedScope,
      premises := [.orthogonalityScope, .worldUnderdetermination,
        .parameterUnderdetermination, .worldChoiceGuidance,
        .parameterGuidance, .periodInputs, .periodIllustration],
      conclusion := .qualifiedScope, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.curvatureSetup, .splitResult, .stationaryResult,
        .nonstationaryResult, .rootResult, .monotoneResult,
        .periodicResult, .periodicTemporalResult, .qualifiedScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .statePhysicalAssumptions =>
      [journalPage "377-379" "state the physical and geometric assumptions"]
  | .adoptOrthogonalTimeChoice =>
      [journalPage "379" "adopt orthogonal time as a calculation choice"]
  | .assembleCurvatureSetup =>
      [journalPage "377-379" "assemble the variable-radius ansatz"
        .reconstructedStep]
  | .supplyBranchSplitCalculation =>
      [journalPage "380" "calculate the mixed-equation branch split"
        .reconstructedStep]
  | .deriveBranchSplit =>
      [journalPage "380" "establish both radius-derivative branches"]
  | .supplyStationaryCalculation =>
      [journalPage "380-381" "integrate and classify the stationary cases"
        .reconstructedStep]
  | .deriveStationaryClassification =>
      [journalPage "381" "state the Einstein and de Sitter alternatives"]
  | .stateNonstationaryMassSetup =>
      [journalPage "382" "take the total mass to be positive"]
  | .supplyNonstationaryCalculation =>
      [equation "(4)-(9)" "381-382"
        "reduce the nonstationary equations and calculate rho = 3A/(kappa R^3) and A = kappa M/(6 pi^2)"
        .reconstructedStep]
  | .deriveRadiusEvolutionFormula =>
      [equation "(4)-(6)" "381"
        "project the literal radius, density, and first-integral equations from the selected nonstationary reduction"]
  | .deriveNonstationaryReduction =>
      [journalPage "381-382" "establish the nonstationary reduction"]
  | .supplyRootCalculation =>
      [equation "(10)" "382-384"
        "calculate roots, critical parameter, forbidden intervals, and time orientation"
        .reconstructedStep]
  | .deriveRootClassification =>
      [journalPage "383-385" "state the complete root classification"]
  | .supplyMonotoneCalculation =>
      [equation "(11)-(13)" "383-384"
        "calculate both monotone worlds and creation durations"
        .reconstructedStep]
  | .supplyExpansionInterpretation =>
      [journalPage "383-384"
        "reconstruct increasing homogeneous radius as expansion"
        .reconstructedStep]
  | .deriveMonotoneWorldAssessment =>
      [journalPage "383-384" "state the qualified monotone-world result"]
  | .supplyPeriodicCalculation =>
      [equation "(14)-(15)" "385"
        "calculate periodic amplitude, period, critical divergence, and approximation"
        .reconstructedStep]
  | .derivePeriodicWorldAssessment =>
      [journalPage "385" "state the periodic-world dynamical result"]
  | .supplyPeriodicTemporalInterpretation =>
      [journalPage "385" "state the two temporal viewpoints"]
  | .derivePeriodicTemporalInterpretation =>
      [journalPage "385" "retain both viewpoints conditionally"]
  | .retainOrthogonalityQualification =>
      [journalPage "379" "retain the lack of physical justification"]
  | .retainWorldUnderdetermination =>
      [journalPage "385-386" "retain actual-world underdetermination"]
  | .retainParameterUnderdetermination =>
      [journalPage "386" "retain cosmological-parameter underdetermination"]
  | .retainWorldChoiceGuidance =>
      [journalPage "386" "retain possible causal and centrifugal guidance"]
  | .retainParameterGuidance =>
      [journalPage "386" "retain possible electrodynamic guidance"]
  | .statePeriodIllustrationInputs =>
      [journalPage "386" "state the zero-parameter and mass illustration"]
  | .supplyPeriodCalculation =>
      [journalPage "386"
        "calculate the illustrative period from the selected parameters"
        .reconstructedStep]
  | .retainPeriodQualification =>
      [journalPage "386"
        "retain the author's non-empirical qualification"]
  | .retainPeriodIllustration =>
      [journalPage "386"
        "retain the calculated period as an illustration only"]
  | .assembleQualifiedScope =>
      [journalPage "379 and 385-386" "assemble all paper qualifications"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble all paper routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def setupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .variableRadiusSetup, kind := .homogeneousCurvatureAnsatz,
    dependsOn := [],
    steps := [.statePhysicalAssumptions, .adoptOrthogonalTimeChoice,
      .assembleCurvatureSetup],
    outputs := [.curvatureSetup] }

def splitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationaryNonstationarySplit, kind := .mixedEquationBranchSplit,
    dependsOn := [.variableRadiusSetup],
    steps := [.supplyBranchSplitCalculation, .deriveBranchSplit],
    outputs := [.splitResult] }

def stationaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationaryClassification, kind := .stationarySpecialCases,
    dependsOn := [.stationaryNonstationarySplit],
    steps := [.supplyStationaryCalculation,
      .deriveStationaryClassification],
    outputs := [.stationaryResult] }

def nonstationaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonstationaryReduction,
    kind := .nonstationaryFieldEquationReduction,
    dependsOn := [.stationaryNonstationarySplit],
    steps := [.stateNonstationaryMassSetup,
      .supplyNonstationaryCalculation, .deriveRadiusEvolutionFormula,
      .deriveNonstationaryReduction],
    outputs := [.nonstationaryResult, .radiusEvolutionFormula] }

def rootRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rootClassification, kind := .parameterAndRootClassification,
    dependsOn := [.nonstationaryReduction],
    steps := [.supplyRootCalculation, .deriveRootClassification],
    outputs := [.rootResult] }

def monotoneRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .monotoneWorldAssessment, kind := .monotoneCreationAndExpansion,
    dependsOn := [.rootClassification],
    steps := [.supplyMonotoneCalculation, .supplyExpansionInterpretation,
      .deriveMonotoneWorldAssessment],
    outputs := [.monotoneResult] }

def periodicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .periodicWorldAssessment, kind := .periodicWorldDynamics,
    dependsOn := [.rootClassification],
    steps := [.supplyPeriodicCalculation, .derivePeriodicWorldAssessment],
    outputs := [.periodicResult] }

def periodicTemporalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .periodicTemporalInterpretation,
    kind := .periodicTemporalViewpoints,
    dependsOn := [.periodicWorldAssessment],
    steps := [.supplyPeriodicTemporalInterpretation,
      .derivePeriodicTemporalInterpretation],
    outputs := [.periodicTemporalResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .epistemicScope,
    kind := .underdeterminationAndIllustrationScope,
    dependsOn := [],
    steps := [.retainOrthogonalityQualification,
      .retainWorldUnderdetermination,
      .retainParameterUnderdetermination, .retainWorldChoiceGuidance,
      .retainParameterGuidance, .statePeriodIllustrationInputs,
      .supplyPeriodCalculation, .retainPeriodQualification,
      .retainPeriodIllustration,
      .assembleQualifiedScope],
    outputs := [.qualifiedScope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.variableRadiusSetup, .stationaryNonstationarySplit,
      .stationaryClassification, .nonstationaryReduction,
      .rootClassification, .monotoneWorldAssessment,
      .periodicWorldAssessment, .periodicTemporalInterpretation,
      .epistemicScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [setupRoute, splitRoute, stationaryRoute, nonstationaryRoute,
    rootRoute, monotoneRoute, periodicRoute, periodicTemporalRoute,
    scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Friedmann homogeneous curvature worlds (1922)"
    sources :=
      [originalPaper "complete original article"
        "original Zeitschrift fur Physik article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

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
    setupRoute.dependsOn = [] ∧
      splitRoute.dependsOn = [.variableRadiusSetup] ∧
      stationaryRoute.dependsOn = [.stationaryNonstationarySplit] ∧
      nonstationaryRoute.dependsOn = [.stationaryNonstationarySplit] ∧
      rootRoute.dependsOn = [.nonstationaryReduction] ∧
      monotoneRoute.dependsOn = [.rootClassification] ∧
      periodicRoute.dependsOn = [.rootClassification] ∧
      periodicTemporalRoute.dependsOn = [.periodicWorldAssessment] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.variableRadiusSetup, .stationaryNonstationarySplit,
          .stationaryClassification, .nonstationaryReduction,
          .rootClassification, .monotoneWorldAssessment,
          .periodicWorldAssessment, .periodicTemporalInterpretation,
          .epistemicScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds setupRoute = [] ∧
      routedArgument.routeDependencyIds splitRoute =
        [.variableRadiusSetup] ∧
      routedArgument.routeDependencyIds stationaryRoute =
        [.stationaryNonstationarySplit, .variableRadiusSetup] ∧
      routedArgument.routeDependencyIds nonstationaryRoute =
        [.stationaryNonstationarySplit, .variableRadiusSetup] ∧
      routedArgument.routeDependencyIds rootRoute =
        [.nonstationaryReduction, .stationaryNonstationarySplit,
          .variableRadiusSetup] ∧
      routedArgument.routeDependencyIds monotoneRoute =
        [.rootClassification, .nonstationaryReduction,
          .stationaryNonstationarySplit, .variableRadiusSetup] ∧
      routedArgument.routeDependencyIds periodicRoute =
        [.rootClassification, .nonstationaryReduction,
          .stationaryNonstationarySplit, .variableRadiusSetup] ∧
      routedArgument.routeDependencyIds periodicTemporalRoute =
        [.periodicWorldAssessment, .rootClassification,
          .nonstationaryReduction, .stationaryNonstationarySplit,
          .variableRadiusSetup] ∧
      routedArgument.routeDependencyIds scopeRoute = [] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.variableRadiusSetup, .stationaryNonstationarySplit,
          .stationaryClassification, .nonstationaryReduction,
          .rootClassification, .monotoneWorldAssessment,
          .periodicWorldAssessment, .periodicTemporalInterpretation,
          .epistemicScope] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    setupRoute.outputs = [.curvatureSetup] ∧
      splitRoute.outputs = [.splitResult] ∧
      stationaryRoute.outputs = [.stationaryResult] ∧
      nonstationaryRoute.outputs =
        [.nonstationaryResult, .radiusEvolutionFormula] ∧
      rootRoute.outputs = [.rootResult] ∧
      monotoneRoute.outputs = [.monotoneResult] ∧
      periodicRoute.outputs = [.periodicResult] ∧
      periodicTemporalRoute.outputs = [.periodicTemporalResult] ∧
      scopeRoute.outputs = [.qualifiedScope] ∧
      completeRoute.outputs = [.completeResult] := by
  native_decide

def calculationAndInterpretationContractSteps :
    List (StepId × ClaimId) :=
  [(.supplyBranchSplitCalculation, .splitCalculation),
   (.supplyStationaryCalculation, .stationaryCalculation),
   (.supplyNonstationaryCalculation, .nonstationaryCalculation),
   (.supplyRootCalculation, .rootCalculation),
   (.supplyMonotoneCalculation, .monotoneCalculation),
   (.supplyExpansionInterpretation, .expansionInterpretation),
   (.supplyPeriodicCalculation, .periodicCalculation),
   (.supplyPeriodicTemporalInterpretation, .periodicTemporalCalculation),
   (.supplyPeriodCalculation, .periodCalculation)]

def isIndependentContract : StepId × ClaimId → Bool
  | (stepId, claimId) =>
      match argument.stepRule? stepId with
      | some ([], conclusion) => conclusion == claimId
      | _ => false

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    calculationAndInterpretationContractSteps.all
      isIndependentContract = true := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateNonstationaryMassSetup =
        some ([], .massSetup) ∧
      argument.stepRule? .statePeriodIllustrationInputs =
        some ([], .periodInputs) ∧
      argument.stepRule? .retainPeriodQualification =
        some ([], .periodQualification) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveBranchSplit =
        some ([.curvatureSetup, .splitCalculation], .splitResult) ∧
      argument.stepRule? .deriveStationaryClassification =
        some ([.splitResult, .stationaryCalculation],
          .stationaryResult) ∧
      argument.stepRule? .deriveRadiusEvolutionFormula =
        some ([.splitResult, .massSetup, .nonstationaryCalculation],
          .radiusEvolutionFormula) ∧
      argument.stepRule? .deriveNonstationaryReduction =
        some ([.splitResult, .massSetup, .nonstationaryCalculation,
          .radiusEvolutionFormula],
          .nonstationaryResult) ∧
      argument.stepRule? .deriveRootClassification =
        some ([.nonstationaryResult, .rootCalculation], .rootResult) ∧
      argument.stepRule? .deriveMonotoneWorldAssessment =
        some ([.rootResult, .monotoneCalculation,
          .expansionInterpretation], .monotoneResult) ∧
      argument.stepRule? .derivePeriodicWorldAssessment =
        some ([.rootResult, .periodicCalculation], .periodicResult) ∧
      argument.stepRule? .derivePeriodicTemporalInterpretation =
        some ([.periodicResult, .periodicTemporalCalculation],
          .periodicTemporalResult) := by
  native_decide

theorem assembly_steps_apply_selected_inputs :
    argument.stepRule? .assembleCurvatureSetup =
        some ([.physicalAssumptions, .orthogonalTimeChoice],
          .curvatureSetup) ∧
      argument.stepRule? .retainPeriodIllustration =
        some ([.periodInputs, .periodCalculation,
          .periodQualification],
          .periodIllustration) ∧
      argument.stepRule? .assembleQualifiedScope =
        some ([.orthogonalityScope, .worldUnderdetermination,
          .parameterUnderdetermination, .worldChoiceGuidance,
          .parameterGuidance, .periodInputs, .periodIllustration],
          .qualifiedScope) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope],
          .completeResult) := by
  native_decide

theorem stationary_and_nonstationary_are_siblings_after_split :
    stationaryRoute.dependsOn = [.stationaryNonstationarySplit] ∧
      nonstationaryRoute.dependsOn = [.stationaryNonstationarySplit] ∧
      ¬stationaryRoute.dependsOn.contains .nonstationaryReduction ∧
      ¬nonstationaryRoute.dependsOn.contains .stationaryClassification := by
  native_decide

theorem monotone_and_periodic_are_siblings_after_roots :
    monotoneRoute.dependsOn = [.rootClassification] ∧
      periodicRoute.dependsOn = [.rootClassification] ∧
      ¬monotoneRoute.dependsOn.contains .periodicWorldAssessment ∧
      ¬periodicRoute.dependsOn.contains .monotoneWorldAssessment := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveBranchSplit =
        some ([.curvatureSetup, .splitCalculation], .splitResult) ∧
      argument.stepRule? .deriveStationaryClassification =
        some ([.splitResult, .stationaryCalculation],
          .stationaryResult) ∧
      argument.stepRule? .deriveRadiusEvolutionFormula =
        some ([.splitResult, .massSetup, .nonstationaryCalculation],
          .radiusEvolutionFormula) ∧
      argument.stepRule? .deriveNonstationaryReduction =
        some ([.splitResult, .massSetup, .nonstationaryCalculation,
          .radiusEvolutionFormula],
          .nonstationaryResult) ∧
      argument.stepRule? .deriveRootClassification =
        some ([.nonstationaryResult, .rootCalculation], .rootResult) ∧
      argument.stepRule? .deriveMonotoneWorldAssessment =
        some ([.rootResult, .monotoneCalculation,
          .expansionInterpretation], .monotoneResult) ∧
      argument.stepRule? .derivePeriodicWorldAssessment =
        some ([.rootResult, .periodicCalculation], .periodicResult) ∧
      argument.stepRule? .derivePeriodicTemporalInterpretation =
        some ([.periodicResult, .periodicTemporalCalculation],
          .periodicTemporalResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope],
          .completeResult) := by
  decide

theorem period_illustration_consumes_selected_parameters_and_qualification :
    argument.stepRule? .retainPeriodIllustration =
      some ([.periodInputs, .periodCalculation,
        .periodQualification],
        .periodIllustration) := by
  decide

theorem periodic_temporal_route_consumes_periodic_assessment :
    periodicTemporalRoute.dependsOn = [.periodicWorldAssessment] ∧
      argument.ClaimReliesOnStep
        .periodicTemporalResult .derivePeriodicWorldAssessment ∧
      ¬argument.ClaimReliesOnStep
        .periodicTemporalResult .deriveMonotoneWorldAssessment := by
  native_decide

theorem complete_result_relies_on_every_substantive_route :
    argument.ClaimReliesOnStep
        .completeResult .assembleCurvatureSetup ∧
      argument.ClaimReliesOnStep .completeResult .deriveBranchSplit ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveStationaryClassification ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveRadiusEvolutionFormula ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveNonstationaryReduction ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveRootClassification ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveMonotoneWorldAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .derivePeriodicWorldAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .derivePeriodicTemporalInterpretation ∧
      argument.ClaimReliesOnStep
        .completeResult .assembleQualifiedScope := by
  native_decide

theorem nonstationary_route_exposes_equations_four_through_six :
    argument.stepRule? .deriveRadiusEvolutionFormula =
        some ([.splitResult, .massSetup, .nonstationaryCalculation],
          .radiusEvolutionFormula) ∧
      nonstationaryRoute.outputs.contains .radiusEvolutionFormula = true := by
  native_decide

theorem curvature_setup_retains_calculational_approximation_status :
    argument.ClaimReliesOnJustification
      .curvatureSetup .controlledApproximation := by
  decide

theorem root_result_is_a_paper_derivation :
    argument.ClaimReliesOnJustification
      .rootResult .paperDerivation := by
  decide

theorem scope_retains_unresolved_expected_and_illustrative_status :
    argument.ClaimReliesOnJustification
        .qualifiedScope .openObligation ∧
      argument.ClaimReliesOnJustification
        .qualifiedScope .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .qualifiedScope .controlledApproximation := by
  decide

end PhysicsLogic.Papers.Friedmann1922
