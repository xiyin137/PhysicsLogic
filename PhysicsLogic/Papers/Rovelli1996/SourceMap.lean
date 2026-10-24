import PhysicsLogic.Logic.Route

/-!
# Rovelli 1996 Source Map

This auxiliary module records provenance, paper order, and epistemic status for
the proposition-valued formalization in `PhysicsLogic.Papers.Rovelli1996`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rovelli1996

open PhysicsLogic.Logic

inductive Atom where
  | thirdPersonMeasurementSetup
  | thirdPersonLinearCalculation
  | relativeRecordInterpretation
  | correlatedRelativeRecords
  | observerRelativeDescriptionSetup
  | observerRelativeDescriptionCalculation
  | distinctRelativeDescriptions
  | correlationInformationSetup
  | correlationInformationCalculation
  | measurementKnownWithoutOutcome
  | observerComparisonSetup
  | observerComparisonCalculation
  | consistentComparisonRecords
  | informationPostulates
  | reconstructionSuperpositionInput
  | reconstructionSupplementaryInput
  | reconstructionCalculation
  | qualifiedReconstruction
  | relationalCommitmentInputs
  | relationalStateAssignment
deriving DecidableEq, Repr

inductive ClaimId where
  | measurementSetup
  | measurementCalculation
  | measurementInterpretation
  | measurementResult
  | relativeSetup
  | relativeCalculation
  | relativeResult
  | informationSetup
  | informationCalculation
  | informationResult
  | comparisonSetup
  | comparisonCalculation
  | comparisonResult
  | reconstructionSetup
  | reconstructionSuperposition
  | reconstructionSupplements
  | reconstructionCalculation
  | reconstructionResult
  | commitmentSetup
  | commitmentResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMeasurementSetup
  | supplyMeasurementCalculation
  | stateMeasurementInterpretation
  | deriveMeasurementResult
  | stateRelativeSetup
  | supplyRelativeCalculation
  | deriveRelativeResult
  | stateInformationSetup
  | supplyInformationCalculation
  | deriveInformationResult
  | stateComparisonSetup
  | supplyComparisonCalculation
  | deriveComparisonResult
  | stateReconstructionSetup
  | stateReconstructionSuperposition
  | stateReconstructionSupplements
  | supplyReconstructionCalculation
  | deriveReconstructionResult
  | stateCommitmentSetup
  | deriveCommitmentResult
deriving DecidableEq, Repr

inductive RouteId where
  | thirdPersonMeasurement
  | relativeDescriptions
  | correlationInformation
  | observerComparison
  | qualifiedReconstruction
  | relationalCommitment
deriving DecidableEq, Repr

inductive RouteKind where
  | linearThirdPersonCorrelation
  | observerRelativeStateAndValue
  | correlationWithoutOutcomeDisclosure
  | physicalRecordComparison
  | incompleteInformationReconstruction
  | relationalInterpretiveCommitment
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "C. Rovelli, Relational Quantum Mechanics, International Journal of Theoretical Physics 35, 1637-1678 (1996), arXiv:quant-ph/9609002v1"
    locator :=
      "arXiv v1 PDF p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .measurementSetup .thirdPersonMeasurementSetup .setupPremise
      [originalPaper 7
        "O measures a two-valued quantity of S while P treats S and O as one quantum system"],
    paperClaim .measurementCalculation .thirdPersonLinearCalculation
      .intermediate
      [originalPaper 8
        "linearity maps the superposed input to two correlated S-O terms"
        .reconstructedStep],
    paperClaim .measurementInterpretation .relativeRecordInterpretation
      .setupPremise
      [originalPaper 9
        "supply the relative-record interpretation without selecting a global outcome"],
    paperClaim .measurementResult .correlatedRelativeRecords .mainConclusion
      [originalPaper 9
        "O has a definite result relative to O while P assigns the correlated state"],

    paperClaim .relativeSetup .observerRelativeDescriptionSetup .setupPremise
      [originalPaper 14
        "state and value assertions require a physical reference system"],
    paperClaim .relativeCalculation .observerRelativeDescriptionCalculation
      .intermediate
      [originalPaper 15
        "the descriptions by O and P are both correct relative descriptions of the event"
        .normalizedStatement],
    paperClaim .relativeResult .distinctRelativeDescriptions .mainConclusion
      [originalPaper 16
        "there is no observer-independent state or value of the system"],

    paperClaim .informationSetup .correlationInformationSetup .setupPremise
      [originalPaper 17
        "P measures a correlation observable of S and O"],
    paperClaim .informationCalculation .correlationInformationCalculation
      .intermediate
      [originalPaper 8
        "equation (2) retains the normalized coefficients under calibrated linear S-O evolution in P's description"
        .normalizedStatement,
       originalPaper 18
        "use the actual equation-(3) projector and retain both nonzero amplitudes; a vanishing amplitude is the explicit exception to outcome ignorance"
        .reconstructedStep],
    paperClaim .informationResult .measurementKnownWithoutOutcome
      .mainConclusion
      [originalPaper 18
        "P may know that O knows a result while not knowing what result O knows"],

    paperClaim .comparisonSetup .observerComparisonSetup .setupPremise
      [originalPaper 18
        "P subsequently measures q and the pointer variable of O",
       originalPaper 33
        "information comparisons require physical interaction",
       originalPaper 35
        "a coherent description including O and P is referred to a further physical observer, distinct from P's own account"
        .normalizedStatement],
    paperClaim .comparisonCalculation .observerComparisonCalculation
      .intermediate
      [originalPaper 19
        "comparison consistency follows from the actual S-O correlation",
       originalPaper 35
        "supply calibrated comparison dynamics and state coordinates relative to the further reference, not an absolute or P-self-referential coherent state"
        .reconstructedStep],
    paperClaim .comparisonResult .consistentComparisonRecords .mainConclusion
      [originalPaper 19
        "when records are compared, the results are consistent",
       originalPaper 9
        "in P's own account, selecting either nonzero outcome component fixes the consistent pointer; this conditioned component is not the original coherent state",
       originalPaper 35
        "the comparison statement must remain relative to its physical reference"],

    paperClaim .reconstructionSetup .informationPostulates .setupPremise
      [originalPaper 24
        "Postulate 1 bounds relevant information and Postulate 2 permits new questions"],
    paperClaim .reconstructionSuperposition .reconstructionSuperpositionInput
      .setupPremise
      [originalPaper 28
        "add the superposition postulate to the information postulates"],
    paperClaim .reconstructionSupplements .reconstructionSupplementaryInput
      .setupPremise
      [originalPaper 28
        "add the supplementary assumptions required for the reconstruction"],
    paperClaim .reconstructionCalculation .reconstructionCalculation
      .intermediate
      [originalPaper 28
        "the superposition postulate and supplementary assumptions are added to recover the formalism"
        .reconstructedStep],
    paperClaim .reconstructionResult .qualifiedReconstruction
      .mainConclusion
      [originalPaper 31
        "the finite-dimensional reconstruction is explicitly described as neither mathematically rigorous nor complete"],

    paperClaim .commitmentSetup .relationalCommitmentInputs .setupPremise
      [originalPaper 10
        "Hypothesis 1 treats all physical systems as equivalent and permits an observer to be described by quantum mechanics",
       originalPaper 16
        "quantum mechanics is taken as complete at the current experimental level",
       originalPaper 22
        "the paper rejects a physical-system/consciousness distinction and treats observation as information between physical systems"],
    paperClaim .commitmentResult .relationalStateAssignment .interpretation
      [originalPaper 38
        "the theory concerns information systems have about one another and rejects a universal observer-independent state"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMeasurementSetup, premises := [],
      conclusion := .measurementSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyMeasurementCalculation,
      premises := [], conclusion := .measurementCalculation,
      inference := .computation, justification := .importedResult },
    { id := .stateMeasurementInterpretation, premises := [],
      conclusion := .measurementInterpretation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveMeasurementResult,
      premises := [.measurementSetup, .measurementCalculation,
        .measurementInterpretation],
      conclusion := .measurementResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRelativeSetup, premises := [],
      conclusion := .relativeSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyRelativeCalculation, premises := [],
      conclusion := .relativeCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveRelativeResult,
      premises := [.relativeSetup, .relativeCalculation],
      conclusion := .relativeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInformationSetup, premises := [],
      conclusion := .informationSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyInformationCalculation, premises := [],
      conclusion := .informationCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveInformationResult,
      premises := [.informationSetup, .informationCalculation],
      conclusion := .informationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateComparisonSetup, premises := [],
      conclusion := .comparisonSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyComparisonCalculation, premises := [],
      conclusion := .comparisonCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveComparisonResult,
      premises := [.comparisonSetup, .comparisonCalculation],
      conclusion := .comparisonResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateReconstructionSetup, premises := [],
      conclusion := .reconstructionSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateReconstructionSuperposition, premises := [],
      conclusion := .reconstructionSuperposition, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateReconstructionSupplements, premises := [],
      conclusion := .reconstructionSupplements, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyReconstructionCalculation,
      premises := [],
      conclusion := .reconstructionCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveReconstructionResult,
      premises := [.reconstructionSetup, .reconstructionSuperposition,
        .reconstructionSupplements, .reconstructionCalculation],
      conclusion := .reconstructionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCommitmentSetup, premises := [],
      conclusion := .commitmentSetup, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveCommitmentResult, premises := [.commitmentSetup],
      conclusion := .commitmentResult, inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateMeasurementSetup =>
      [originalPaper 7 "state the O-S-P measurement arrangement"]
  | .supplyMeasurementCalculation =>
      [originalPaper 8 "apply linear evolution to the superposed input"
        .reconstructedStep]
  | .stateMeasurementInterpretation =>
      [originalPaper 9 "state the relative-record interpretation"]
  | .deriveMeasurementResult =>
      [originalPaper 9 "separate the records relative to O and P"]
  | .stateRelativeSetup =>
      [originalPaper 14 "make the reference system explicit"]
  | .supplyRelativeCalculation =>
      [originalPaper 15 "compare the two relative descriptions"
        .normalizedStatement]
  | .deriveRelativeResult =>
      [originalPaper 16 "exclude an absolute state assignment"]
  | .stateInformationSetup =>
      [originalPaper 17 "introduce P's correlation measurement"]
  | .supplyInformationCalculation =>
      [originalPaper 8 "supply calibrated linear evolution and the actual coefficients in P's description"
        .normalizedStatement,
       originalPaper 18 "retain both nonzero coefficients for the distinction between certain correlation and an unknown individual outcome"
        .reconstructedStep]
  | .deriveInformationResult =>
      [originalPaper 18 "distinguish knowing that from knowing which"]
  | .stateComparisonSetup =>
      [originalPaper 18 "introduce the later physical comparison",
       originalPaper 35 "specify the further physical reference for a coherent account including O and P"
        .normalizedStatement]
  | .supplyComparisonCalculation =>
      [originalPaper 19 "retain the correlated S-O input",
       originalPaper 35 "supply calibrated interaction and exact state representations in the further reference account; derive record agreement from them"
        .reconstructedStep]
  | .deriveComparisonResult =>
      [originalPaper 19 "infer consistency of compared records",
       originalPaper 9 "P's own conditioned component has the corresponding definite pointer",
       originalPaper 35 "keep this statement relative, without identifying descriptions from distinct reference systems"]
  | .stateReconstructionSetup =>
      [originalPaper 24 "state the two information postulates"]
  | .stateReconstructionSuperposition =>
      [originalPaper 28 "state the superposition input"]
  | .stateReconstructionSupplements =>
      [originalPaper 28 "state the supplementary reconstruction inputs"]
  | .supplyReconstructionCalculation =>
      [originalPaper 28 "add superposition and supplementary assumptions"
        .reconstructedStep]
  | .deriveReconstructionResult =>
      [originalPaper 31 "retain the finite-dimensional and incomplete scope"]
  | .stateCommitmentSetup =>
      [originalPaper 11 "treat observers as ordinary physical systems",
       originalPaper 16 "retain completeness and relational assignments"]
  | .deriveCommitmentResult =>
      [originalPaper 38 "state the relational interpretation"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def thirdPersonMeasurementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thirdPersonMeasurement, kind := .linearThirdPersonCorrelation,
    dependsOn := [],
    steps := [.stateMeasurementSetup, .supplyMeasurementCalculation,
      .stateMeasurementInterpretation, .deriveMeasurementResult],
    outputs := [.measurementResult] }

def relativeDescriptionsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativeDescriptions, kind := .observerRelativeStateAndValue,
    dependsOn := [],
    steps := [.stateRelativeSetup, .supplyRelativeCalculation,
      .deriveRelativeResult],
    outputs := [.relativeResult] }

def correlationInformationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correlationInformation,
    kind := .correlationWithoutOutcomeDisclosure, dependsOn := [],
    steps := [.stateInformationSetup, .supplyInformationCalculation,
      .deriveInformationResult],
    outputs := [.informationResult] }

def observerComparisonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observerComparison, kind := .physicalRecordComparison,
    dependsOn := [],
    steps := [.stateComparisonSetup, .supplyComparisonCalculation,
      .deriveComparisonResult],
    outputs := [.comparisonResult] }

def qualifiedReconstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedReconstruction,
    kind := .incompleteInformationReconstruction, dependsOn := [],
    steps := [.stateReconstructionSetup, .stateReconstructionSuperposition,
      .stateReconstructionSupplements, .supplyReconstructionCalculation,
      .deriveReconstructionResult],
    outputs := [.reconstructionResult] }

def relationalCommitmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relationalCommitment, kind := .relationalInterpretiveCommitment,
    dependsOn := [],
    steps := [.stateCommitmentSetup, .deriveCommitmentResult],
    outputs := [.commitmentResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [thirdPersonMeasurementRoute, relativeDescriptionsRoute,
    correlationInformationRoute, observerComparisonRoute,
    qualifiedReconstructionRoute, relationalCommitmentRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Rovelli relational quantum mechanics",
    sources :=
      [originalPaper 1 "complete original paper, arXiv v1 PDF pp. 1-50"],
    claims := claims, steps := steps,
    mainConclusion := .relativeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by native_decide
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by native_decide

theorem routes_have_exact_predecessor_graph :
    thirdPersonMeasurementRoute.dependsOn = [] ∧
      relativeDescriptionsRoute.dependsOn = [] ∧
      correlationInformationRoute.dependsOn = [] ∧
      observerComparisonRoute.dependsOn = [] ∧
      qualifiedReconstructionRoute.dependsOn = [] ∧
      relationalCommitmentRoute.dependsOn = [] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateMeasurementSetup =
        some ([], .measurementSetup) ∧
      argument.stepRule? .supplyMeasurementCalculation =
        some ([], .measurementCalculation) ∧
      argument.stepRule? .stateMeasurementInterpretation =
        some ([], .measurementInterpretation) ∧
      argument.stepRule? .stateRelativeSetup =
        some ([], .relativeSetup) ∧
      argument.stepRule? .supplyRelativeCalculation =
        some ([], .relativeCalculation) ∧
      argument.stepRule? .stateInformationSetup =
        some ([], .informationSetup) ∧
      argument.stepRule? .supplyInformationCalculation =
        some ([], .informationCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateComparisonSetup =
        some ([], .comparisonSetup) ∧
      argument.stepRule? .supplyComparisonCalculation =
        some ([], .comparisonCalculation) ∧
      argument.stepRule? .stateReconstructionSetup =
        some ([], .reconstructionSetup) ∧
      argument.stepRule? .stateReconstructionSuperposition =
        some ([], .reconstructionSuperposition) ∧
      argument.stepRule? .stateReconstructionSupplements =
        some ([], .reconstructionSupplements) ∧
      argument.stepRule? .supplyReconstructionCalculation =
        some ([], .reconstructionCalculation) ∧
      argument.stepRule? .stateCommitmentSetup =
        some ([], .commitmentSetup) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveMeasurementResult =
        some ([.measurementSetup, .measurementCalculation,
          .measurementInterpretation], .measurementResult) ∧
      argument.stepRule? .deriveRelativeResult =
        some ([.relativeSetup, .relativeCalculation], .relativeResult) ∧
      argument.stepRule? .deriveInformationResult =
        some ([.informationSetup, .informationCalculation],
          .informationResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveComparisonResult =
        some ([.comparisonSetup, .comparisonCalculation],
          .comparisonResult) ∧
      argument.stepRule? .deriveReconstructionResult =
        some ([.reconstructionSetup, .reconstructionSuperposition,
          .reconstructionSupplements, .reconstructionCalculation],
          .reconstructionResult) ∧
      argument.stepRule? .deriveCommitmentResult =
        some ([.commitmentSetup], .commitmentResult) := by
  native_decide

theorem reconstruction_calculation_is_explicitly_imported :
    argument.ClaimReliesOnJustification
      .reconstructionCalculation .importedResult := by decide

end PhysicsLogic.Papers.Rovelli1996
