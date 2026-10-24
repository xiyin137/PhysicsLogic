import PhysicsLogic.Logic.Route

/-!
# Bell 1966 Source Map

This auxiliary module records provenance, paper order, and epistemic status.
The proposition-valued physics is in `PhysicsLogic.Papers.Bell1966`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bell1966

open PhysicsLogic.Logic

inductive Atom where
  | spinHalfConstructionCalculation
  | spinHalfEquationsOneThroughThreeFormula
  | spinHalfDispersionFreeDecomposition
  | vonNeumannNoGoCalculation
  | vonNeumannConditionalConclusion
  | spinHalfEscapeFromVonNeumann
  | compatibleValueAdditivity
  | jauchPironNoGoCalculation
  | arrangementIndependentMeetRuleRejected
  | referenceContextsAvailable
  | projectorConstraintsExtensional
  | gleasonObstructionCalculation
  | contextIndependentProjectorStateExcluded
  | contextualProjectorDecomposition
  | contextualAssignmentEscape
  | completeApparatusDispositionChangesValue
  | bohmCompletion
  | bohmNonfactorableSetup
  | bohmTrajectoryCalculation
  | bohmEquationsEightAndNineFormula
  | bohmNonlocalModel
  | universalNonlocalityNotProved
  | qualifiedLocalityConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | spinCalculation
  | spinFormula
  | spinDecomposition
  | vonNeumannCalculation
  | vonNeumannConditional
  | vonNeumannEscape
  | compatibleAdditivity
  | jauchPironCalculation
  | meetRuleRejected
  | referenceAvailability
  | constraintExtensionality
  | gleasonCalculation
  | noncontextualStateExcluded
  | contextualConstruction
  | contextualEscape
  | apparatusDependence
  | bohmCompletion
  | bohmSetup
  | bohmCalculation
  | bohmFormula
  | bohmNonlocality
  | universalQualification
  | localityConclusion
deriving DecidableEq, Repr

inductive StepId where
  | supplySpinCalculation
  | retainSpinFormula
  | deriveSpinDecomposition
  | supplyVonNeumannCalculation
  | deriveVonNeumannConditional
  | compareSpinConstructionWithVonNeumann
  | stateCompatibleAdditivity
  | supplyJauchPironCalculation
  | rejectArrangementIndependentMeetRule
  | stateReferenceAvailability
  | stateConstraintExtensionality
  | supplyGleasonCalculation
  | excludeContextIndependentProjectorState
  | supplyContextualConstruction
  | deriveContextualEscape
  | inferApparatusDependence
  | stateBohmCompletion
  | stateBohmNonfactorableSetup
  | supplyBohmTrajectoryCalculation
  | retainBohmFormula
  | deriveBohmNonlocality
  | stateUniversalQualification
  | retainQualifiedLocalityConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | spinHalfConstruction
  | vonNeumannCritique
  | jauchPironCritique
  | gleasonObstruction
  | contextualEscape
  | bohmLocality
deriving DecidableEq, Repr

inductive RouteKind where
  | explicitHiddenVariableConstruction
  | rejectedIncompatibleAdditivityPremise
  | rejectedCrossArrangementLogicalPremise
  | importedProjectorNoGo
  | contextualHiddenVariableConstruction
  | qualifiedNonlocalCompletion
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. S. Bell, On the Problem of Hidden Variables in Quantum Mechanics, SLAC-PUB-44 / Reviews of Modern Physics 38 (1966) 447-452"
    locator :=
      "SLAC preprint p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .spinCalculation .spinHalfConstructionCalculation
      .intermediate
      [originalPaper 4
        "section II specifies the spin-one-half hidden variable and equations (1)-(3)"
        .reconstructedStep,
       originalPaper 5
        "uniform averaging over the hidden parameter gives the quantum expectation value"
        .reconstructedStep],
    paperClaim .spinFormula .spinHalfEquationsOneThroughThreeFormula
      .intermediate
      [originalPaper 4
        "equations (1)-(2) retain the Pauli observable and its two eigenvalues"
        .directStatement,
       originalPaper 5
        "equation (3) and its uniform lambda average retain Bell's explicit hidden-value rule"
        .directStatement,
       originalPaper 5
        "the binary hidden-outcome sign selects an allowed eigenvalue even at the isolated lambda=-1/2 threshold; a ternary zero sign would create a forbidden third outcome"
        .normalizedStatement],
    paperClaim .spinDecomposition .spinHalfDispersionFreeDecomposition
      .mainConclusion
      [originalPaper 5
        "the construction is a concrete possibility previously thought excluded"],

    paperClaim .vonNeumannCalculation .vonNeumannNoGoCalculation
      .intermediate
      [originalPaper 5
        "section III combines dispersion freedom with linear expectation values for arbitrary Hermitian sums"
        .reconstructedStep],
    paperClaim .vonNeumannConditional .vonNeumannConditionalConclusion
      .intermediate
      [originalPaper 6
        "dispersion-free values cannot obey the imposed unrestricted linearity"
        .normalizedStatement],
    paperClaim .vonNeumannEscape .spinHalfEscapeFromVonNeumann
      .mainConclusion
      [originalPaper 6
        "incompatible sums require distinct experiments and hidden states need not be individually additive",
       originalPaper 6
        "the sigma_x and sigma_y Stern-Gerlach outcomes can each be +1 while the distinct sigma_x+sigma_y apparatus has the positive eigenvalue sqrt(2)"
        .reconstructedStep,
       originalPaper 7
        "the formal proof does not justify unqualified hidden-variable impossibility"],

    paperClaim .compatibleAdditivity .compatibleValueAdditivity
      .setupPremise
      [originalPaper 6
        "Bell's spin construction retains additivity for commuting operators"],
    paperClaim .jauchPironCalculation .jauchPironNoGoCalculation
      .intermediate
      [originalPaper 7
        "section IV states the projection additivity and intersection axioms"
        .reconstructedStep,
       originalPaper 8
        "the two-dimensional projector construction derives a contradiction"
        .reconstructedStep,
       originalPaper 9
        "rank-one projectors onto (1,0) and (3/5,4/5) are noncommuting, can each receive hidden value one in distinct arrangements, and have zero meet"
        .reconstructedStep],
    paperClaim .meetRuleRejected .arrangementIndependentMeetRuleRejected
      .mainConclusion
      [originalPaper 9
        "the logical conjunction analogy improperly identifies results from differently oriented apparatus"],

    paperClaim .referenceAvailability .referenceContextsAvailable
      .setupPremise
      [originalPaper 10
        "section V considers every projector as measurable in some complete orthogonal arrangement"
        .normalizedStatement],
    paperClaim .constraintExtensionality .projectorConstraintsExtensional
      .setupPremise
      [originalPaper 10
        "the commuting projector sum rule constrains each complete orthogonal set"
        .normalizedStatement],
    paperClaim .gleasonCalculation .gleasonObstructionCalculation
      .intermediate
      [originalPaper 10
        "Bell states the dimension-greater-than-two corollary of Gleason"
        .directStatement,
       originalPaper 10
        "equations (4)-(7) reconstruct the needed projector obstruction"
        .reconstructedStep],
    paperClaim .noncontextualStateExcluded
      .contextIndependentProjectorStateExcluded .mainConclusion
      [originalPaper 13
        "no dispersion-free state satisfies the commuting projector constraints when one value is assigned independently of context"],

    paperClaim .contextualConstruction .contextualProjectorDecomposition
      .intermediate
      [originalPaper 14
        "Bell orders the projectors of a complete apparatus and assigns one outcome using a uniformly averaged hidden parameter"
        .reconstructedStep,
       originalPaper 14
        "the same projector has Born weight 1/2 in both contexts but occupies cumulative intervals [0,1/2) and [1/2,1), giving hidden outcomes 1 and 0 at lambda=1/4"
        .reconstructedStep],
    paperClaim .contextualEscape .contextualAssignmentEscape
      .mainConclusion
      [originalPaper 14
        "the construction avoids Gleason because a projector result depends on the other projectors measured with it"],
    paperClaim .apparatusDependence
      .completeApparatusDispositionChangesValue .mainConclusion
      [originalPaper 13
        "the result may depend on the complete disposition of the apparatus"],

    paperClaim .bohmCompletion .bohmCompletion .setupPremise
      [originalPaper 15
        "section VI presents Bohm's position completion as the most successful spacetime account",
       originalPaper 16
        "configuration density and the guidance equations reproduce position statistics"
        .reconstructedStep],
    paperClaim .bohmSetup .bohmNonfactorableSetup .setupPremise
      [originalPaper 16
        "two-particle spin analysis is represented by a nonfactorizable spin-amplitude matrix, positive configuration density, and distinct distant analyzing fields; these data alone do not establish a remote-field-dependent guidance current"],
    paperClaim .bohmCalculation .bohmTrajectoryCalculation
      .intermediate
      [originalPaper 16
        "equations (8)-(9) make the first guidance current depend on the second apparatus; dividing its distinct current values by the same positive configuration density gives distinct local trajectory velocities"
        .reconstructedStep],
    paperClaim .bohmFormula .bohmEquationsEightAndNineFormula
      .intermediate
      [originalPaper 15
        "equation (8) retains the two-spin-particle Schrodinger equation with both analyzing fields"
        .directStatement,
       originalPaper 16
        "the configuration density and equation (9) retain both guidance velocities"
        .directStatement],
    paperClaim .bohmNonlocality .bohmNonlocalModel .mainConclusion
      [originalPaper 17
        "Bohm's theory contains an explicit current-to-guidance mechanism by which one apparatus changes the local velocity and affects a distant result"],
    paperClaim .universalQualification .universalNonlocalityNotProved
      .setupPremise
      [originalPaper 17
        "Bell stresses that no proof was then known that every hidden-variable account must have this character"],
    paperClaim .localityConclusion .qualifiedLocalityConclusion
      .mainConclusion
      [originalPaper 17
        "Bell proposes future impossibility proofs based on locality or separability rather than arbitrary additivity axioms"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .supplySpinCalculation, premises := [],
      conclusion := .spinCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainSpinFormula, premises := [.spinCalculation],
      conclusion := .spinFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveSpinDecomposition, premises := [.spinCalculation],
      conclusion := .spinDecomposition, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyVonNeumannCalculation,
      premises := [],
      conclusion := .vonNeumannCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVonNeumannConditional,
      premises := [.spinCalculation, .vonNeumannCalculation],
      conclusion := .vonNeumannConditional,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .compareSpinConstructionWithVonNeumann,
      premises := [.spinCalculation, .vonNeumannConditional],
      conclusion := .vonNeumannEscape,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateCompatibleAdditivity,
      premises := [],
      conclusion := .compatibleAdditivity,
      inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyJauchPironCalculation,
      premises := [],
      conclusion := .jauchPironCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .rejectArrangementIndependentMeetRule,
      premises := [.spinCalculation, .compatibleAdditivity,
        .jauchPironCalculation],
      conclusion := .meetRuleRejected,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateReferenceAvailability, premises := [],
      conclusion := .referenceAvailability, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateConstraintExtensionality, premises := [],
      conclusion := .constraintExtensionality, inference := .introduce,
      justification := .logicalRule },
    { id := .supplyGleasonCalculation,
      premises := [],
      conclusion := .gleasonCalculation, inference := .computation,
      justification := .importedResult },
    { id := .excludeContextIndependentProjectorState,
      premises := [.referenceAvailability, .constraintExtensionality,
        .gleasonCalculation],
      conclusion := .noncontextualStateExcluded,
      inference := .logicalComposition,
      justification := .importedResult },

    { id := .supplyContextualConstruction,
      premises := [],
      conclusion := .contextualConstruction,
      inference := .computation,
      justification := .paperDerivation },
    { id := .deriveContextualEscape,
      premises := [.constraintExtensionality, .gleasonCalculation,
        .contextualConstruction],
      conclusion := .contextualEscape,
      inference := .obstruction,
      justification := .paperDerivation },
    { id := .inferApparatusDependence,
      premises := [.contextualConstruction],
      conclusion := .apparatusDependence,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateBohmCompletion, premises := [],
      conclusion := .bohmCompletion, inference := .introduce,
      justification := .importedResult },
    { id := .stateBohmNonfactorableSetup,
      premises := [],
      conclusion := .bohmSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBohmTrajectoryCalculation,
      premises := [],
      conclusion := .bohmCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainBohmFormula, premises := [.bohmCalculation],
      conclusion := .bohmFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveBohmNonlocality,
      premises := [.bohmCompletion, .bohmSetup, .bohmCalculation],
      conclusion := .bohmNonlocality,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateUniversalQualification, premises := [],
      conclusion := .universalQualification,
      inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedLocalityConclusion,
      premises := [.bohmNonlocality, .universalQualification],
      conclusion := .localityConclusion,
      inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .supplySpinCalculation =>
      [originalPaper 4 "evaluate the spin-one-half construction"
        .reconstructedStep]
  | .retainSpinFormula =>
      [originalPaper 4
        "retain equations (1)-(2) before the abstract decomposition",
       originalPaper 5
        "retain equation (3) and the uniform lambda average"]
  | .deriveSpinDecomposition =>
      [originalPaper 5 "uniformly average the dispersion-free states"
        .reconstructedStep]
  | .supplyVonNeumannCalculation =>
      [originalPaper 5 "apply unrestricted expectation additivity"
        .reconstructedStep]
  | .deriveVonNeumannConditional =>
      [originalPaper 6 "compare linear values with the nonlinear spectrum"
        .reconstructedStep]
  | .compareSpinConstructionWithVonNeumann =>
      [originalPaper 7 "use the explicit construction to expose the extra premise"
        .reconstructedStep]
  | .stateCompatibleAdditivity =>
      [originalPaper 6 "retain additivity only for commuting operators"
        .reconstructedStep]
  | .supplyJauchPironCalculation =>
      [originalPaper 8 "apply the projection intersection axioms"
        .reconstructedStep]
  | .rejectArrangementIndependentMeetRule =>
      [originalPaper 9 "separate logical conjunction from distinct measurements"
        .reconstructedStep]
  | .stateReferenceAvailability =>
      [originalPaper 10 "select complete orthogonal projector contexts"
        .reconstructedStep]
  | .stateConstraintExtensionality =>
      [originalPaper 10 "state the complete-set projector sum constraint"
        .reconstructedStep]
  | .supplyGleasonCalculation =>
      [originalPaper 10 "invoke and reconstruct the needed Gleason corollary"
        .reconstructedStep]
  | .excludeContextIndependentProjectorState =>
      [originalPaper 13 "derive the dispersion-free obstruction"
        .reconstructedStep]
  | .supplyContextualConstruction =>
      [originalPaper 14 "assign one projector outcome per ordered apparatus"
        .reconstructedStep]
  | .deriveContextualEscape =>
      [originalPaper 14 "average context-indexed assignments"
        .reconstructedStep]
  | .inferApparatusDependence =>
      [originalPaper 13 "identify dependence on the complete apparatus"
        .reconstructedStep]
  | .stateBohmCompletion =>
      [originalPaper 15 "select Bohm's position completion"
        .reconstructedStep]
  | .stateBohmNonfactorableSetup =>
      [originalPaper 16 "select the entangled two-particle setup"
        .reconstructedStep]
  | .supplyBohmTrajectoryCalculation =>
      [originalPaper 16 "apply the guidance equations"
        .reconstructedStep]
  | .retainBohmFormula =>
      [originalPaper 15 "retain equation (8) before the nonlocality result",
       originalPaper 16
        "retain the density and equation (9) before the nonlocality result"]
  | .deriveBohmNonlocality =>
      [originalPaper 17 "infer distant apparatus dependence"
        .reconstructedStep]
  | .stateUniversalQualification =>
      [originalPaper 17 "retain the absence of a universal proof"
        .reconstructedStep]
  | .retainQualifiedLocalityConclusion =>
      [originalPaper 17 "replace arbitrary axioms by locality or separability"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def spinRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinHalfConstruction,
    kind := .explicitHiddenVariableConstruction,
    dependsOn := [],
    steps := [.supplySpinCalculation, .retainSpinFormula,
      .deriveSpinDecomposition],
    outputs := [.spinCalculation, .spinFormula, .spinDecomposition] }

def vonNeumannRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vonNeumannCritique,
    kind := .rejectedIncompatibleAdditivityPremise,
    dependsOn := [.spinHalfConstruction],
    steps := [.supplyVonNeumannCalculation,
      .deriveVonNeumannConditional,
      .compareSpinConstructionWithVonNeumann],
    outputs := [.vonNeumannEscape] }

def jauchPironRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .jauchPironCritique,
    kind := .rejectedCrossArrangementLogicalPremise,
    dependsOn := [.spinHalfConstruction],
    steps := [.stateCompatibleAdditivity, .supplyJauchPironCalculation,
      .rejectArrangementIndependentMeetRule],
    outputs := [.meetRuleRejected] }

def gleasonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gleasonObstruction,
    kind := .importedProjectorNoGo,
    dependsOn := [],
    steps := [.stateReferenceAvailability,
      .stateConstraintExtensionality, .supplyGleasonCalculation,
      .excludeContextIndependentProjectorState],
    outputs := [.referenceAvailability, .constraintExtensionality,
      .gleasonCalculation, .noncontextualStateExcluded] }

def contextualRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .contextualEscape,
    kind := .contextualHiddenVariableConstruction,
    dependsOn := [.gleasonObstruction],
    steps := [.supplyContextualConstruction, .deriveContextualEscape,
      .inferApparatusDependence],
    outputs := [.contextualEscape, .apparatusDependence] }

def bohmRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bohmLocality,
    kind := .qualifiedNonlocalCompletion,
    dependsOn := [],
    steps := [.stateBohmCompletion, .stateBohmNonfactorableSetup,
      .supplyBohmTrajectoryCalculation, .retainBohmFormula,
      .deriveBohmNonlocality,
      .stateUniversalQualification, .retainQualifiedLocalityConclusion],
    outputs := [.bohmFormula, .localityConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [spinRoute, vonNeumannRoute, jauchPironRoute, gleasonRoute,
    contextualRoute, bohmRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Bell's 1966 analysis of hidden-variable no-go arguments"
    sources :=
      [originalPaper 1 "complete original SLAC preprint, pp. 1-21"]
    claims := claims
    steps := steps
    mainConclusion := .localityConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    spinRoute.dependsOn = [] ∧
      vonNeumannRoute.dependsOn = [.spinHalfConstruction] ∧
      jauchPironRoute.dependsOn = [.spinHalfConstruction] ∧
      gleasonRoute.dependsOn = [] ∧
      contextualRoute.dependsOn = [.gleasonObstruction] ∧
      bohmRoute.dependsOn = [] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySpinCalculation =
        some ([], .spinCalculation) ∧
      argument.stepRule? .supplyVonNeumannCalculation =
        some ([], .vonNeumannCalculation) ∧
      argument.stepRule? .stateCompatibleAdditivity =
        some ([], .compatibleAdditivity) ∧
      argument.stepRule? .supplyJauchPironCalculation =
        some ([], .jauchPironCalculation) ∧
      argument.stepRule? .stateReferenceAvailability =
        some ([], .referenceAvailability) ∧
      argument.stepRule? .stateConstraintExtensionality =
        some ([], .constraintExtensionality) ∧
      argument.stepRule? .supplyGleasonCalculation =
        some ([], .gleasonCalculation) ∧
      argument.stepRule? .supplyContextualConstruction =
        some ([], .contextualConstruction) ∧
      argument.stepRule? .stateBohmCompletion =
        some ([], .bohmCompletion) ∧
      argument.stepRule? .stateBohmNonfactorableSetup =
        some ([], .bohmSetup) ∧
      argument.stepRule? .supplyBohmTrajectoryCalculation =
        some ([], .bohmCalculation) ∧
      argument.stepRule? .stateUniversalQualification =
        some ([], .universalQualification) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainSpinFormula =
        some ([.spinCalculation], .spinFormula) ∧
      argument.stepRule? .deriveSpinDecomposition =
        some ([.spinCalculation], .spinDecomposition) ∧
      argument.stepRule? .deriveVonNeumannConditional =
        some ([.spinCalculation, .vonNeumannCalculation],
          .vonNeumannConditional) ∧
      argument.stepRule? .compareSpinConstructionWithVonNeumann =
        some ([.spinCalculation, .vonNeumannConditional],
          .vonNeumannEscape) ∧
      argument.stepRule? .rejectArrangementIndependentMeetRule =
        some ([.spinCalculation, .compatibleAdditivity,
          .jauchPironCalculation], .meetRuleRejected) ∧
      argument.stepRule? .excludeContextIndependentProjectorState =
        some ([.referenceAvailability, .constraintExtensionality,
          .gleasonCalculation], .noncontextualStateExcluded) ∧
      argument.stepRule? .deriveContextualEscape =
        some ([.constraintExtensionality, .gleasonCalculation,
          .contextualConstruction], .contextualEscape) ∧
      argument.stepRule? .inferApparatusDependence =
        some ([.contextualConstruction], .apparatusDependence) ∧
      argument.stepRule? .deriveBohmNonlocality =
        some ([.bohmCompletion, .bohmSetup, .bohmCalculation],
          .bohmNonlocality) ∧
      argument.stepRule? .retainBohmFormula =
        some ([.bohmCalculation], .bohmFormula) ∧
      argument.stepRule? .retainQualifiedLocalityConclusion =
        some ([.bohmNonlocality, .universalQualification],
          .localityConclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .vonNeumannEscape .supplySpinCalculation ∧
      argument.ClaimReliesOnStep
        .meetRuleRejected .supplySpinCalculation ∧
      argument.ClaimReliesOnStep
        .contextualEscape .stateConstraintExtensionality ∧
      argument.ClaimReliesOnStep
        .contextualEscape .supplyGleasonCalculation := by
  native_decide

theorem gleason_exclusion_retains_imported_mathematics :
    argument.ClaimReliesOnJustification
      .noncontextualStateExcluded .importedResult := by decide

theorem contextual_escape_retains_paper_construction :
    argument.ClaimReliesOnJustification
      .contextualEscape .paperDerivation := by decide

theorem apparatus_dependence_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .apparatusDependence .interpretiveInference := by decide

theorem locality_conclusion_retains_open_universal_question :
    argument.ClaimReliesOnJustification
      .localityConclusion .openObligation := by decide

end PhysicsLogic.Papers.Bell1966
