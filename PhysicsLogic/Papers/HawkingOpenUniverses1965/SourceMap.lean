import PhysicsLogic.Logic.Route

/-!
# Hawking 1965 Open-Universe Source Map

This auxiliary module records provenance and route order in Hawking's
original Letter. Physical semantics are defined in
`PhysicsLogic.Papers.HawkingOpenUniverses1965`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HawkingOpenUniverses1965

open PhysicsLogic.Logic

inductive Atom where
  | historicalMotivation
  | earlierSymmetryScope
  | openUniverseModelSetup
  | largeSphereConvergenceCalculation
  | printedLargeSphereConvergenceFormula
  | pastTrappedSurface
  | homogeneousGlobalSetup
  | homogeneousPastCompletenessHypothesis
  | importedHomogeneousFocusingCalculation
  | homogeneousFocusingResult
  | importedHomogeneousBoundaryCalculation
  | homogeneousBoundaryResult
  | importedHomogeneousTopologyCalculation
  | homogeneousPastIncompleteness
  | perturbationLocalInputs
  | perturbationSetup
  | perturbationCalculation
  | perturbedPastTrappedSurface
  | perturbedGlobalSetup
  | perturbedPastCompletenessHypothesis
  | importedPerturbedFocusingCalculation
  | perturbedFocusingResult
  | importedPerturbedBoundaryCalculation
  | perturbedBoundaryResult
  | importedPerturbedTopologyCalculation
  | perturbedPastIncompleteness
  | localIrregularityInterpretation
  | robustPastIncompleteness
  | weakerGlobalConditions
  | weakerGlobalCalculation
  | weakerGlobalReplacement
  | physicalSingularityInterpretation
  | paperScope
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | historicalMotivation
  | symmetryScope
  | modelSetup
  | convergenceCalculation
  | convergenceFormula
  | trappedResult
  | homogeneousGlobal
  | homogeneousCompletenessHypothesis
  | homogeneousFocusingCalculation
  | homogeneousFocusingResult
  | homogeneousBoundaryCalculation
  | homogeneousBoundaryResult
  | homogeneousTopologyCalculation
  | homogeneousIncompleteness
  | perturbationInputs
  | perturbationSetup
  | perturbationCalculation
  | perturbedTrapped
  | perturbedGlobal
  | perturbedCompletenessHypothesis
  | perturbedFocusingCalculation
  | perturbedFocusingResult
  | perturbedBoundaryCalculation
  | perturbedBoundaryResult
  | perturbedTopologyCalculation
  | perturbedIncompleteness
  | irregularityInterpretation
  | robustIncompleteness
  | weakerConditions
  | weakerCalculation
  | weakerResult
  | physicalInterpretation
  | scope
  | conclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateHistoricalMotivation
  | deriveSymmetryScope
  | stateOpenModel
  | supplyLargeSphereCalculation
  | retainPrintedLargeSphereFormula
  | derivePastTrappedSurface
  | stateHomogeneousGlobal
  | supposeHomogeneousPastCompleteness
  | supplyHomogeneousFocusingCalculation
  | deriveHomogeneousFocusing
  | supplyHomogeneousBoundaryCalculation
  | deriveHomogeneousBoundary
  | supplyHomogeneousTopologyCalculation
  | deriveHomogeneousIncompleteness
  | statePerturbationInputs
  | derivePerturbationSetup
  | supplyPerturbationCalculation
  | derivePerturbedTrappedSurface
  | statePerturbedGlobal
  | supposePerturbedPastCompleteness
  | supplyPerturbedFocusingCalculation
  | derivePerturbedFocusing
  | supplyPerturbedBoundaryCalculation
  | derivePerturbedBoundary
  | supplyPerturbedTopologyCalculation
  | derivePerturbedIncompleteness
  | stateIrregularityInterpretation
  | deriveRobustIncompleteness
  | stateWeakerConditions
  | supplyWeakerCalculation
  | deriveWeakerReplacement
  | statePhysicalInterpretation
  | statePaperScope
  | retainQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | historicalScope
  | pastTrappedSurface
  | homogeneousIncompleteness
  | perturbationRobustness
  | weakerGlobalConditions
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | exactSymmetryLimitation
  | flatOpenLargeSphereCalculation
  | importedPenroseGlobalRoute
  | finiteMarginStability
  | matterFlowGlobalReplacement
  | directionalOpenUniverseScope
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. W. Hawking, Occurrence of Singularities in Open Universes, Physical Review Letters 15, 689-690 (1965)"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .historicalMotivation .historicalMotivation .setupPremise
      [originalPaper "p. 689, column 1"
        "observed expansion, higher past density without creation, and prior results tied to exact flow restrictions"],
    paperClaim .symmetryScope .earlierSymmetryScope .mainConclusion
      [originalPaper "p. 689, column 1"
        "the claim that generic perturbations avoid singularity remains to be tested"],

    paperClaim .modelSetup .openUniverseModelSetup .setupPremise
      [originalPaper "p. 689, equation (1)"
        "Robertson-Walker metric dt^2-R^2[dr^2/(1-Kr^2)+r^2(dtheta^2+sin^2(theta)dphi^2)] admits K=-1,0,+1; the proved argument selects K=0 or K=-1, and a compact K=-1 quotient has a noncompact deck-translation cover and inherited past incompleteness"],
    paperClaim .convergenceCalculation .largeSphereConvergenceCalculation
      .intermediate
      [originalPaper "p. 689, columns 1-2"
        "calculate the independent inward and outward past-directed null convergences orthogonal to a sufficiently large two-sphere"
        .reconstructedStep],
    paperClaim .convergenceFormula
      .printedLargeSphereConvergenceFormula .intermediate
      [originalPaper "p. 689, column 2"
        "retain both displayed rho branches, the Friedmann density rewrite, and a common finite strictly positive large-radius convergence margin"],
    paperClaim .trappedResult .pastTrappedSurface .mainConclusion
      [originalPaper "p. 689, column 2"
        "for sufficiently large radius both past-directed families converge, so the sphere is closed and trapped"],

    paperClaim .homogeneousGlobal .homogeneousGlobalSetup .setupPremise
      [originalPaper "pp. 689-690"
        "normal energy, global time orientation, and a noncompact Cauchy hypersurface; a negatively curved compact original quotient is distinguished from its noncompact covering space"],
    paperClaim .homogeneousCompletenessHypothesis
      .homogeneousPastCompletenessHypothesis .setupPremise
      [originalPaper "pp. 689-690"
        "temporarily suppose past-directed null completeness when applying Penrose's theorem"],
    paperClaim .homogeneousFocusingCalculation
      .importedHomogeneousFocusingCalculation .intermediate
      [originalPaper "pp. 689-690"
        "import Penrose's trapped-surface focusing theorem as a conditional contract"
        .reconstructedStep],
    paperClaim .homogeneousFocusingResult .homogeneousFocusingResult
      .intermediate
      [originalPaper "pp. 689-690"
        "apply the imported focusing contract under temporary completeness"
        .reconstructedStep],
    paperClaim .homogeneousBoundaryCalculation
      .importedHomogeneousBoundaryCalculation .intermediate
      [originalPaper "pp. 689-690"
        "import the compact causal-boundary part of Penrose's theorem as a conditional contract"
        .reconstructedStep],
    paperClaim .homogeneousBoundaryResult .homogeneousBoundaryResult
      .intermediate
      [originalPaper "pp. 689-690"
        "apply the imported compact-boundary contract under temporary completeness"
        .reconstructedStep],
    paperClaim .homogeneousTopologyCalculation
      .importedHomogeneousTopologyCalculation .intermediate
      [originalPaper "pp. 689-690"
        "import the noncompact-Cauchy global obstruction in Penrose's theorem"
        .reconstructedStep],
    paperClaim .homogeneousIncompleteness .homogeneousPastIncompleteness
      .mainConclusion
      [originalPaper "pp. 689-690"
        "the expanding flat or open model has a physical singularity or incomplete spacetime toward the past"],

    paperClaim .perturbationInputs .perturbationLocalInputs .setupPremise
      [originalPaper "p. 690, column 1"
        "select a large-scale-similar nonsymmetric perturbation with bound delta satisfying 0 <= delta < epsilon, where epsilon > 0 is the shared past-null convergence margin"],
    paperClaim .perturbationSetup .perturbationSetup .intermediate
      [originalPaper "p. 690, column 1"
        "combine epsilon > 0, the strict delta < epsilon bound, and independent inward/outward convergence-deviation bounds"],
    paperClaim .perturbationCalculation .perturbationCalculation .intermediate
      [originalPaper "p. 690, column 1"
        "each independently perturbed past-null convergence remains strictly positive when its deviation is at most delta < epsilon"
        .reconstructedStep],
    paperClaim .perturbedTrapped .perturbedPastTrappedSurface .intermediate
      [originalPaper "p. 690, column 1"
        "the perturbed spacetime still contains a closed past-trapped surface"],
    paperClaim .perturbedGlobal .perturbedGlobalSetup .setupPremise
      [originalPaper "p. 690, column 1"
        "retain the energy, time-orientation, and noncompact global conditions for the nearby universe"],
    paperClaim .perturbedCompletenessHypothesis
      .perturbedPastCompletenessHypothesis .setupPremise
      [originalPaper "p. 690, column 1"
        "temporarily suppose past-directed null completeness in the perturbed spacetime"],
    paperClaim .perturbedFocusingCalculation
      .importedPerturbedFocusingCalculation .intermediate
      [originalPaper "p. 690, column 1"
        "retain the imported focusing contract for the perturbed trapped surface"
        .reconstructedStep],
    paperClaim .perturbedFocusingResult .perturbedFocusingResult
      .intermediate
      [originalPaper "p. 690, column 1"
        "apply the focusing contract to the perturbed temporary-completeness branch"
        .reconstructedStep],
    paperClaim .perturbedBoundaryCalculation
      .importedPerturbedBoundaryCalculation .intermediate
      [originalPaper "p. 690, column 1"
        "retain the imported compact-boundary contract in the perturbed model"
        .reconstructedStep],
    paperClaim .perturbedBoundaryResult .perturbedBoundaryResult
      .intermediate
      [originalPaper "p. 690, column 1"
        "apply the compact-boundary contract to the perturbed branch"
        .reconstructedStep],
    paperClaim .perturbedTopologyCalculation
      .importedPerturbedTopologyCalculation .intermediate
      [originalPaper "p. 690, column 1"
        "retain the imported noncompact global obstruction in the perturbed model"
        .reconstructedStep],
    paperClaim .perturbedIncompleteness .perturbedPastIncompleteness
      .intermediate
      [originalPaper "p. 690, column 1"
        "discharge perturbed past completeness by the imported Penrose contradiction"],
    paperClaim .irregularityInterpretation .localIrregularityInterpretation
      .intermediate
      [originalPaper "p. 690, column 1"
        "interpret persistence of incompleteness as refuting avoidance by local irregularities"],
    paperClaim .robustIncompleteness .robustPastIncompleteness .mainConclusion
      [originalPaper "p. 690, column 1"
        "a universe similar on large scales but without exact local symmetry remains past incomplete"],

    paperClaim .weakerConditions .weakerGlobalConditions .setupPremise
      [originalPaper "p. 690, columns 1-2, conditions (d)-(e)"
        "unique timelike Ricci-eigenvector matter flow, no closed timelike lines in the cover, a complete connected noncompact spacelike hypersurface, pointwise rho >= rho_min > 0, and a uniformly bounded normal-flow scalar product"],
    paperClaim .weakerCalculation .weakerGlobalCalculation .intermediate
      [originalPaper "p. 690, columns 1-2"
        "use the matter congruence to replace the original Cauchy-surface assumption"
        .reconstructedStep],
    paperClaim .weakerResult .weakerGlobalReplacement .mainConclusion
      [originalPaper "p. 690, column 2"
        "the unique matter eigenflow, causal cover, complete connected noncompact surface, positive density lower bound, and uniform flow-tilt bound provide the weaker global alternative"],

    paperClaim .physicalInterpretation .physicalSingularityInterpretation
      .intermediate
      [originalPaper "pp. 689-690"
        "describe the incomplete result using the paper's physical-singularity terminology"],
    paperClaim .scope .paperScope .setupPremise
      [originalPaper "p. 690, column 2"
        "the K=+1 closed-universe extension is deferred; past geodesic incompleteness neither establishes future incompleteness nor proves curvature divergence"],
    paperClaim .conclusion .qualifiedConclusion .mainConclusion
      [originalPaper "p. 690"
        "retain past direction, perturbative robustness, physical interpretation, and the open closed-universe extension"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateHistoricalMotivation, premises := [],
      conclusion := .historicalMotivation, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveSymmetryScope, premises := [.historicalMotivation],
      conclusion := .symmetryScope, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOpenModel, premises := [],
      conclusion := .modelSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyLargeSphereCalculation, premises := [],
      conclusion := .convergenceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedLargeSphereFormula,
      premises := [.modelSetup, .convergenceCalculation],
      conclusion := .convergenceFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .derivePastTrappedSurface,
      premises := [.modelSetup, .convergenceCalculation],
      conclusion := .trappedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHomogeneousGlobal, premises := [],
      conclusion := .homogeneousGlobal, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supposeHomogeneousPastCompleteness,
      premises := [.homogeneousGlobal, .trappedResult],
      conclusion := .homogeneousCompletenessHypothesis,
      inference := .introduce,
      justification := .reductioHypothesis },
    { id := .supplyHomogeneousFocusingCalculation, premises := [],
      conclusion := .homogeneousFocusingCalculation,
      inference := .transport, justification := .importedResult },
    { id := .deriveHomogeneousFocusing,
      premises := [.homogeneousGlobal, .trappedResult,
        .homogeneousCompletenessHypothesis,
        .homogeneousFocusingCalculation],
      conclusion := .homogeneousFocusingResult, inference := .transport,
      justification := .importedResult },
    { id := .supplyHomogeneousBoundaryCalculation, premises := [],
      conclusion := .homogeneousBoundaryCalculation,
      inference := .transport, justification := .importedResult },
    { id := .deriveHomogeneousBoundary,
      premises := [.homogeneousGlobal, .trappedResult,
        .homogeneousCompletenessHypothesis, .homogeneousFocusingResult,
        .homogeneousBoundaryCalculation],
      conclusion := .homogeneousBoundaryResult, inference := .transport,
      justification := .importedResult },
    { id := .supplyHomogeneousTopologyCalculation, premises := [],
      conclusion := .homogeneousTopologyCalculation,
      inference := .transport, justification := .importedResult },
    { id := .deriveHomogeneousIncompleteness,
      premises := [.homogeneousCompletenessHypothesis,
        .homogeneousGlobal, .trappedResult, .homogeneousBoundaryResult,
        .homogeneousTopologyCalculation],
      conclusion := .homogeneousIncompleteness,
      inference := .obstruction,
      justification := .logicalRule,
      discharges := [.supposeHomogeneousPastCompleteness] },

    { id := .statePerturbationInputs, premises := [],
      conclusion := .perturbationInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .derivePerturbationSetup,
      premises := [.trappedResult, .perturbationInputs],
      conclusion := .perturbationSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyPerturbationCalculation, premises := [],
      conclusion := .perturbationCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .derivePerturbedTrappedSurface,
      premises := [.perturbationSetup, .perturbationCalculation],
      conclusion := .perturbedTrapped, inference := .deformation,
      justification := .controlledApproximation },
    { id := .statePerturbedGlobal, premises := [],
      conclusion := .perturbedGlobal, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supposePerturbedPastCompleteness,
      premises := [.perturbedGlobal, .perturbedTrapped],
      conclusion := .perturbedCompletenessHypothesis,
      inference := .introduce,
      justification := .reductioHypothesis },
    { id := .supplyPerturbedFocusingCalculation, premises := [],
      conclusion := .perturbedFocusingCalculation,
      inference := .transport, justification := .importedResult },
    { id := .derivePerturbedFocusing,
      premises := [.perturbedGlobal, .perturbedTrapped,
        .perturbedCompletenessHypothesis,
        .perturbedFocusingCalculation],
      conclusion := .perturbedFocusingResult, inference := .transport,
      justification := .importedResult },
    { id := .supplyPerturbedBoundaryCalculation, premises := [],
      conclusion := .perturbedBoundaryCalculation,
      inference := .transport, justification := .importedResult },
    { id := .derivePerturbedBoundary,
      premises := [.perturbedGlobal, .perturbedTrapped,
        .perturbedCompletenessHypothesis, .perturbedFocusingResult,
        .perturbedBoundaryCalculation],
      conclusion := .perturbedBoundaryResult, inference := .transport,
      justification := .importedResult },
    { id := .supplyPerturbedTopologyCalculation, premises := [],
      conclusion := .perturbedTopologyCalculation,
      inference := .transport, justification := .importedResult },
    { id := .derivePerturbedIncompleteness,
      premises := [.perturbedCompletenessHypothesis, .perturbedGlobal,
        .perturbedTrapped, .perturbedBoundaryResult,
        .perturbedTopologyCalculation],
      conclusion := .perturbedIncompleteness,
      inference := .obstruction,
      justification := .logicalRule,
      discharges := [.supposePerturbedPastCompleteness] },
    { id := .stateIrregularityInterpretation, premises := [],
      conclusion := .irregularityInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveRobustIncompleteness,
      premises := [.perturbedIncompleteness,
        .irregularityInterpretation],
      conclusion := .robustIncompleteness,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateWeakerConditions, premises := [],
      conclusion := .weakerConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyWeakerCalculation, premises := [],
      conclusion := .weakerCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveWeakerReplacement,
      premises := [.weakerConditions, .weakerCalculation],
      conclusion := .weakerResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePhysicalInterpretation, premises := [],
      conclusion := .physicalInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .statePaperScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.robustIncompleteness, .physicalInterpretation, .scope],
      conclusion := .conclusion, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateHistoricalMotivation =>
      [originalPaper "p. 689" "state expansion and the exact-symmetry background"]
  | .deriveSymmetryScope =>
      [originalPaper "p. 689" "isolate the perturbation claim"]
  | .stateOpenModel =>
      [originalPaper "p. 689, equation (1)" "state the K=0 or K=-1 model"]
  | .supplyLargeSphereCalculation =>
      [originalPaper "p. 689" "calculate the two null convergences"
        .reconstructedStep]
  | .retainPrintedLargeSphereFormula =>
      [originalPaper "p. 689"
        "retain the printed rho, Friedmann-density, and finite-margin formulas"]
  | .derivePastTrappedSurface =>
      [originalPaper "p. 689" "identify a closed past-trapped sphere"]
  | .stateHomogeneousGlobal =>
      [originalPaper "pp. 689-690" "state Penrose's global conditions"]
  | .supposeHomogeneousPastCompleteness =>
      [originalPaper "pp. 689-690"
        "suppose past null completeness for the imported contradiction"]
  | .supplyHomogeneousFocusingCalculation =>
      [originalPaper "pp. 689-690"
        "retain Penrose's conditional focusing result as an imported contract"]
  | .deriveHomogeneousFocusing =>
      [originalPaper "pp. 689-690"
        "apply the imported focusing contract under temporary completeness"]
  | .supplyHomogeneousBoundaryCalculation =>
      [originalPaper "pp. 689-690"
        "retain Penrose's conditional compact-boundary result as an imported contract"]
  | .deriveHomogeneousBoundary =>
      [originalPaper "pp. 689-690"
        "apply the imported compact-boundary contract"]
  | .supplyHomogeneousTopologyCalculation =>
      [originalPaper "pp. 689-690"
        "retain Penrose's noncompact-Cauchy obstruction as an imported contract"]
  | .deriveHomogeneousIncompleteness =>
      [originalPaper "pp. 689-690" "infer past incompleteness"]
  | .statePerturbationInputs =>
      [originalPaper "p. 690" "state small perturbation and lost local symmetry"]
  | .derivePerturbationSetup =>
      [originalPaper "p. 690"
        "combine the inherited finite margin with the small perturbation"]
  | .supplyPerturbationCalculation =>
      [originalPaper "p. 690" "preserve positive convergence"
        .reconstructedStep]
  | .derivePerturbedTrappedSurface =>
      [originalPaper "p. 690" "preserve the trapped surface"]
  | .statePerturbedGlobal =>
      [originalPaper "p. 690" "retain global assumptions nearby"]
  | .supposePerturbedPastCompleteness =>
      [originalPaper "p. 690"
        "suppose perturbed past null completeness for contradiction"]
  | .supplyPerturbedFocusingCalculation =>
      [originalPaper "p. 690"
        "retain the imported focusing contract for the perturbed sphere"]
  | .derivePerturbedFocusing =>
      [originalPaper "p. 690"
        "apply the focusing contract under perturbed temporary completeness"]
  | .supplyPerturbedBoundaryCalculation =>
      [originalPaper "p. 690"
        "retain the imported compact-boundary contract nearby"]
  | .derivePerturbedBoundary =>
      [originalPaper "p. 690"
        "apply compact-boundary reasoning nearby"]
  | .supplyPerturbedTopologyCalculation =>
      [originalPaper "p. 690"
        "retain the imported global obstruction nearby"]
  | .derivePerturbedIncompleteness =>
      [originalPaper "p. 690" "discharge perturbed past null completeness"]
  | .stateIrregularityInterpretation =>
      [originalPaper "p. 690" "interpret the result as robustness to local irregularity"]
  | .deriveRobustIncompleteness =>
      [originalPaper "p. 690" "infer incompleteness without exact local symmetry"]
  | .stateWeakerConditions =>
      [originalPaper "p. 690, conditions (d)-(e)" "state weaker global data"]
  | .supplyWeakerCalculation =>
      [originalPaper "p. 690" "use the matter flow to replace the Cauchy condition"
        .reconstructedStep]
  | .deriveWeakerReplacement =>
      [originalPaper "p. 690" "record the weaker replacement"]
  | .statePhysicalInterpretation =>
      [originalPaper "pp. 689-690" "use physical-singularity terminology"]
  | .statePaperScope =>
      [originalPaper "p. 690" "defer closed universes and extensions"]
  | .retainQualifiedConclusion =>
      [originalPaper "p. 690" "retain direction, robustness, and open scope"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def historicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .historicalScope, kind := .exactSymmetryLimitation,
    dependsOn := [],
    steps := [.stateHistoricalMotivation, .deriveSymmetryScope],
    outputs := [.symmetryScope] }

def trappedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pastTrappedSurface, kind := .flatOpenLargeSphereCalculation,
    dependsOn := [],
    steps := [.stateOpenModel, .supplyLargeSphereCalculation,
      .retainPrintedLargeSphereFormula, .derivePastTrappedSurface],
    outputs := [.trappedResult, .convergenceFormula] }

def homogeneousRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .homogeneousIncompleteness, kind := .importedPenroseGlobalRoute,
    dependsOn := [.pastTrappedSurface],
    steps := [.stateHomogeneousGlobal,
      .supposeHomogeneousPastCompleteness,
      .supplyHomogeneousFocusingCalculation,
      .deriveHomogeneousFocusing,
      .supplyHomogeneousBoundaryCalculation,
      .deriveHomogeneousBoundary,
      .supplyHomogeneousTopologyCalculation,
      .deriveHomogeneousIncompleteness],
    outputs := [.homogeneousIncompleteness] }

def perturbationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbationRobustness, kind := .finiteMarginStability,
    dependsOn := [.pastTrappedSurface],
    steps := [.statePerturbationInputs, .derivePerturbationSetup,
      .supplyPerturbationCalculation,
      .derivePerturbedTrappedSurface, .statePerturbedGlobal,
      .supposePerturbedPastCompleteness,
      .supplyPerturbedFocusingCalculation,
      .derivePerturbedFocusing,
      .supplyPerturbedBoundaryCalculation,
      .derivePerturbedBoundary,
      .supplyPerturbedTopologyCalculation,
      .derivePerturbedIncompleteness, .stateIrregularityInterpretation,
      .deriveRobustIncompleteness],
    outputs := [.robustIncompleteness] }

def weakerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .weakerGlobalConditions, kind := .matterFlowGlobalReplacement,
    dependsOn := [],
    steps := [.stateWeakerConditions, .supplyWeakerCalculation,
      .deriveWeakerReplacement],
    outputs := [.weakerResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .directionalOpenUniverseScope,
    dependsOn := [.perturbationRobustness],
    steps := [.statePhysicalInterpretation, .statePaperScope,
      .retainQualifiedConclusion],
    outputs := [.conclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [historicalRoute, trappedRoute, homogeneousRoute, perturbationRoute,
    weakerRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Hawking singularities in open universes (1965)"
    sources := [originalPaper "pp. 689-690" "complete original journal Letter"]
    claims := claims
    steps := steps
    mainConclusion := .conclusion }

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
    historicalRoute.dependsOn = [] ∧
      trappedRoute.dependsOn = [] ∧
      homogeneousRoute.dependsOn = [.pastTrappedSurface] ∧
      perturbationRoute.dependsOn = [.pastTrappedSurface] ∧
      weakerRoute.dependsOn = [] ∧
      scopeRoute.dependsOn = [.perturbationRobustness] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds historicalRoute = [] ∧
      routedArgument.routeDependencyIds trappedRoute = [] ∧
      routedArgument.routeDependencyIds homogeneousRoute =
        [.pastTrappedSurface] ∧
      routedArgument.routeDependencyIds perturbationRoute =
        [.pastTrappedSurface] ∧
      routedArgument.routeDependencyIds weakerRoute = [] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.perturbationRobustness, .pastTrappedSurface] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    historicalRoute.outputs = [.symmetryScope] ∧
      trappedRoute.outputs = [.trappedResult, .convergenceFormula] ∧
      homogeneousRoute.outputs = [.homogeneousIncompleteness] ∧
      perturbationRoute.outputs = [.robustIncompleteness] ∧
      weakerRoute.outputs = [.weakerResult] ∧
      scopeRoute.outputs = [.conclusion] := by
  native_decide

theorem source_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateHistoricalMotivation =
        some ([], .historicalMotivation) ∧
      argument.stepRule? .stateOpenModel =
        some ([], .modelSetup) ∧
      argument.stepRule? .stateHomogeneousGlobal =
        some ([], .homogeneousGlobal) ∧
      argument.stepRule? .statePerturbationInputs =
        some ([], .perturbationInputs) ∧
      argument.stepRule? .statePerturbedGlobal =
        some ([], .perturbedGlobal) ∧
      argument.stepRule? .stateWeakerConditions =
        some ([], .weakerConditions) ∧
      argument.stepRule? .statePhysicalInterpretation =
        some ([], .physicalInterpretation) ∧
      argument.stepRule? .statePaperScope =
        some ([], .scope) := by
  native_decide

theorem reductio_hypotheses_use_selected_branch_inputs :
    argument.stepRule? .supposeHomogeneousPastCompleteness =
        some ([.homogeneousGlobal, .trappedResult],
          .homogeneousCompletenessHypothesis) ∧
      argument.stepRule? .supposePerturbedPastCompleteness =
        some ([.perturbedGlobal, .perturbedTrapped],
          .perturbedCompletenessHypothesis) := by
  native_decide

-- Implication-shaped calculations and interpretive bridges are source
-- contracts. Only result steps apply them to checked semantic premises.
theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyLargeSphereCalculation =
        some ([], .convergenceCalculation) ∧
      argument.stepRule? .supplyHomogeneousFocusingCalculation =
        some ([], .homogeneousFocusingCalculation) ∧
      argument.stepRule? .supplyHomogeneousBoundaryCalculation =
        some ([], .homogeneousBoundaryCalculation) ∧
      argument.stepRule? .supplyHomogeneousTopologyCalculation =
        some ([], .homogeneousTopologyCalculation) ∧
      argument.stepRule? .supplyPerturbationCalculation =
        some ([], .perturbationCalculation) ∧
      argument.stepRule? .supplyPerturbedFocusingCalculation =
        some ([], .perturbedFocusingCalculation) ∧
      argument.stepRule? .supplyPerturbedBoundaryCalculation =
        some ([], .perturbedBoundaryCalculation) ∧
      argument.stepRule? .supplyPerturbedTopologyCalculation =
        some ([], .perturbedTopologyCalculation) ∧
      argument.stepRule? .stateIrregularityInterpretation =
        some ([], .irregularityInterpretation) ∧
      argument.stepRule? .supplyWeakerCalculation =
        some ([], .weakerCalculation) := by
  native_decide

theorem homogeneous_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSymmetryScope =
        some ([.historicalMotivation], .symmetryScope) ∧
      argument.stepRule? .derivePastTrappedSurface =
        some ([.modelSetup, .convergenceCalculation],
          .trappedResult) ∧
      argument.stepRule? .retainPrintedLargeSphereFormula =
        some ([.modelSetup, .convergenceCalculation],
          .convergenceFormula) ∧
      argument.stepRule? .deriveHomogeneousFocusing =
        some ([.homogeneousGlobal, .trappedResult,
          .homogeneousCompletenessHypothesis,
          .homogeneousFocusingCalculation],
          .homogeneousFocusingResult) ∧
      argument.stepRule? .deriveHomogeneousBoundary =
        some ([.homogeneousGlobal, .trappedResult,
          .homogeneousCompletenessHypothesis,
          .homogeneousFocusingResult,
          .homogeneousBoundaryCalculation],
          .homogeneousBoundaryResult) ∧
      argument.stepRule? .deriveHomogeneousIncompleteness =
        some ([.homogeneousCompletenessHypothesis,
          .homogeneousGlobal, .trappedResult,
          .homogeneousBoundaryResult,
          .homogeneousTopologyCalculation],
          .homogeneousIncompleteness) := by
  native_decide

theorem perturbed_and_final_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePerturbationSetup =
        some ([.trappedResult, .perturbationInputs],
          .perturbationSetup) ∧
      argument.stepRule? .derivePerturbedTrappedSurface =
        some ([.perturbationSetup, .perturbationCalculation],
          .perturbedTrapped) ∧
      argument.stepRule? .derivePerturbedFocusing =
        some ([.perturbedGlobal, .perturbedTrapped,
          .perturbedCompletenessHypothesis,
          .perturbedFocusingCalculation],
          .perturbedFocusingResult) ∧
      argument.stepRule? .derivePerturbedBoundary =
        some ([.perturbedGlobal, .perturbedTrapped,
          .perturbedCompletenessHypothesis,
          .perturbedFocusingResult,
          .perturbedBoundaryCalculation],
          .perturbedBoundaryResult) ∧
      argument.stepRule? .derivePerturbedIncompleteness =
        some ([.perturbedCompletenessHypothesis,
          .perturbedGlobal, .perturbedTrapped,
          .perturbedBoundaryResult,
          .perturbedTopologyCalculation],
          .perturbedIncompleteness) ∧
      argument.stepRule? .deriveRobustIncompleteness =
        some ([.perturbedIncompleteness,
          .irregularityInterpretation], .robustIncompleteness) ∧
      argument.stepRule? .deriveWeakerReplacement =
        some ([.weakerConditions, .weakerCalculation],
          .weakerResult) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.robustIncompleteness, .physicalInterpretation,
          .scope], .conclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .convergenceFormula .supplyLargeSphereCalculation ∧
      argument.ClaimReliesOnStep
        .homogeneousIncompleteness .derivePastTrappedSurface ∧
      argument.ClaimReliesOnStep
        .perturbationSetup .derivePastTrappedSurface ∧
      argument.ClaimReliesOnStep
        .conclusion .deriveRobustIncompleteness := by
  native_decide

theorem trapped_route_exposes_printed_convergence_formula :
    trappedRoute.outputs = [.trappedResult, .convergenceFormula] ∧
      argument.stepRule? .retainPrintedLargeSphereFormula =
        some ([.modelSetup, .convergenceCalculation],
          .convergenceFormula) ∧
      argument.ClaimReliesOnStep
        .convergenceFormula .supplyLargeSphereCalculation := by
  native_decide

theorem robust_result_retains_controlled_perturbation_status :
    argument.ClaimReliesOnJustification
      .robustIncompleteness .controlledApproximation := by
  decide

theorem incompleteness_retains_imported_global_theorem :
    argument.ClaimReliesOnJustification
      .homogeneousIncompleteness .importedResult := by
  decide

theorem incompleteness_reductios_are_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by
  native_decide

theorem incompleteness_outputs_discharge_past_completeness :
    argument.ClaimIndependentOfJustification
        .homogeneousIncompleteness .reductioHypothesis ∧
      argument.ClaimIndependentOfJustification
        .robustIncompleteness .reductioHypothesis := by
  native_decide

theorem final_conclusion_retains_interpretive_and_open_status :
    argument.ClaimReliesOnJustification
        .conclusion .interpretiveInference ∧
      argument.ClaimReliesOnJustification
        .conclusion .openObligation := by
  decide

end PhysicsLogic.Papers.HawkingOpenUniverses1965
