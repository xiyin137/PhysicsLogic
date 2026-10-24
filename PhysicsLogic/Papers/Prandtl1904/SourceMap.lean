import PhysicsLogic.Logic.Route

/-!
# Prandtl 1904 Source Map

Auxiliary provenance and paper order for *Ueber Fluessigkeitsbewegung bei
sehr kleiner Reibung*. Proposition-valued fluid, limit, evidence, and causal
semantics live in `PhysicsLogic.Papers.Prandtl1904`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Prandtl1904

open PhysicsLogic.Logic

inductive Atom where
  | smallViscosityProblemSetup
  | smallViscosityRegimeCalculation
  | establishedRegimeSplit
  | vorticityAndAccumulationCalculation
  | establishedVorticityAndAccumulation
  | boundaryLayerSurfacePathScope
  | boundaryLayerReductionCalculation
  | establishedBoundaryLayerReduction
  | steadyPlanarBoundaryLayerEquationFormula
  | flatPlateCalculation
  | establishedFlatPlateResult
  | separationCalculation
  | directedAdversePressureRise
  | separationEnergyInterpretation
  | separationThresholdScope
  | establishedSeparationResult
  | coupledDescriptionAndLimitCalculation
  | establishedCoupledDescriptionAndLimit
  | visualizationSetup
  | qualitativeVisualizationCalculation
  | visualizationScopeAssessment
  | establishedQualitativeVisualization
  | visualizationEvidenceAssessment
  | visualizationModelSupport
  | controlledSuctionObservation
  | suctionMediation
  | suctionExplanationBridge
  | establishedSuctionIntervention
  | suctionEvidenceAssessment
  | suctionModelDiscrimination
  | completePaperResult
  | epistemicScopeAssessment
  | qualifiedCompletePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | smallViscositySetup
  | regimeCalculation
  | regimeSplit
  | vorticityCalculation
  | vorticityResult
  | boundaryReductionScope
  | boundaryReductionCalculation
  | boundaryReduction
  | boundaryEquationFormula
  | flatPlateCalculation
  | flatPlateResult
  | separationCalculation
  | directedPressureRise
  | separationInterpretation
  | separationScope
  | separationResult
  | coupledLimitCalculation
  | coupledLimitResult
  | visualizationSetup
  | visualizationCalculation
  | visualizationScope
  | visualizationResult
  | visualizationEvidence
  | visualizationSupport
  | suctionObservation
  | suctionMediation
  | suctionExplanationBridge
  | suctionResult
  | suctionEvidence
  | suctionDiscrimination
  | completeResult
  | epistemicScope
  | qualifiedResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSmallViscositySetup
  | supplyRegimeCalculation
  | deriveRegimeSplit
  | supplyVorticityCalculation
  | deriveVorticityResult
  | retainBoundaryReductionScope
  | supplyBoundaryReduction
  | deriveBoundaryReduction
  | retainBoundaryEquationFormula
  | supplyFlatPlateCalculation
  | deriveFlatPlateResult
  | supplySeparationCalculation
  | deriveDirectedPressureRise
  | stateSeparationInterpretation
  | retainSeparationScope
  | deriveSeparationResult
  | supplyCoupledLimitCalculation
  | deriveCoupledLimitResult
  | stateVisualizationSetup
  | supplyVisualizationCalculation
  | retainVisualizationScope
  | deriveVisualizationResult
  | supplyVisualizationEvidence
  | deriveVisualizationSupport
  | supplySuctionObservation
  | stateSuctionMediation
  | stateSuctionExplanationBridge
  | deriveSuctionResult
  | supplySuctionEvidence
  | deriveSuctionDiscrimination
  | assembleCompleteResult
  | retainEpistemicScope
  | deriveQualifiedResult
deriving DecidableEq, Repr

inductive RouteId where
  | smallViscosityRegime
  | boundaryVorticity
  | boundaryLayerReduction
  | flatPlateDrag
  | flowSeparation
  | coupledSingularLimit
  | qualitativeVisualization
  | suctionIntervention
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | bulkBoundaryRegimeSplit
  | boundaryOriginAndCyclicAccumulation
  | thinLayerEquationReduction
  | similarityAndNumericalDrag
  | adversePressureSeparation
  | mutuallyCoupledDescriptionsAndSelectedLimit
  | waterChannelQualitativeEvidence
  | targetedLayerInterception
  | qualifiedBoundaryLayerAssessment
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Ludwig Prandtl, Ueber Fluessigkeitsbewegung bei sehr kleiner Reibung, Verhandlungen des dritten Internationalen Mathematiker-Kongresses, Heidelberg 1904 (Teubner, 1905), 484-491"
    locator := pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .smallViscositySetup .smallViscosityProblemSetup .setupPremise
      [originalPaper "pp. 484-485"
        "state incompressible viscous dynamics with inertia, identify the technologically relevant small-viscosity regime, and contrast it with the poorly observed globally inviscid sphere motion"],
    paperClaim .regimeCalculation .smallViscosityRegimeCalculation
      .intermediate
      [originalPaper "p. 485"
        "neglect viscosity only away from large velocity differences or accumulated action, while retaining arbitrarily small viscosity as dynamically effective"
        .reconstructedStep],
    paperClaim .regimeSplit .establishedRegimeSplit .mainConclusion
      [originalPaper "pp. 484-485"
        "establish a bulk-local inviscid approximation rather than a globally inviscid description"
        .normalizedStatement],

    paperClaim .vorticityCalculation .vorticityAndAccumulationCalculation
      .intermediate
      [originalPaper "pp. 485-486"
        "derive boundary-origin vorticity, accumulation in cyclic motion, and constant vorticity within closed-streamline regions"
        .reconstructedStep],
    paperClaim .vorticityResult .establishedVorticityAndAccumulation
      .mainConclusion
      [originalPaper "pp. 485-486"
        "retain irrotational admissibility together with boundary-generated and temporally accumulated viscous effects"
        .normalizedStatement],

    paperClaim .boundaryReductionScope .boundaryLayerSurfacePathScope
      .setupPremise
      [originalPaper "p. 486"
        "retain the not-too-long path along the wall before claiming a thin transition layer"],
    paperClaim .boundaryReductionCalculation
      .boundaryLayerReductionCalculation .intermediate
      [originalPaper "pp. 486-487"
        "under the retained wall-path scope, match both velocity components of the possibly moving wall, recover the free-fluid tangential velocity, and use second-order viscosity scaling to retain first-order layer thickness and normal velocity, outer pressure, systematic omissions, the displayed steady planar momentum and continuity equations, numerical marching, and wall singularities"
        .reconstructedStep],
    paperClaim .boundaryReduction .establishedBoundaryLayerReduction
      .mainConclusion
      [originalPaper "pp. 486-487"
        "establish the short-wall-path-scoped thin transition-layer description, its displayed steady planar equation pair, matching to both velocity components of the possibly moving wall, and coupling to the outer velocity and pressure fields"
        .normalizedStatement],
    paperClaim .boundaryEquationFormula
      .steadyPlanarBoundaryLayerEquationFormula .intermediate
      [originalPaper "p. 487"
        "retain the displayed steady planar tangential-momentum and incompressibility equations together with value-level moving-wall and free-fluid velocity matching as a separate formula claim"],

    paperClaim .flatPlateCalculation .flatPlateCalculation .intermediate
      [originalPaper "p. 487 and Fig. 1"
        "apply u=f(y/sqrt(x)) to the same reduced-flow fields; retain numerical profile, outer matching, wall regularity, and positive slope as explicit calculation inputs before deriving wall traction and its integral"
        .reconstructedStep],
    paperClaim .flatPlateResult .establishedFlatPlateResult .mainConclusion
      [originalPaper "p. 487 and Fig. 1"
        "retain the numerical profile report and actual integrated viscous force, without assigning exactness or an invented error interval to the incomplete printed coefficient 1,1..."
        .normalizedStatement],

    paperClaim .separationCalculation .separationCalculation .intermediate
      [originalPaper "pp. 487-488 and Figs. 2-6"
        "calculate wall separation at an externally fixed location, shed boundary vorticity into the free fluid, retain the global flow change, and vary only layer thickness with viscosity"
        .reconstructedStep],
    paperClaim .directedPressureRise .directedAdversePressureRise
      .intermediate
      [originalPaper "p. 488"
        "derive a positive flow-directed pressure derivative and actual higher downstream pressure along the outer velocity; the necessary condition follows the physical flow rather than an unsigned positive coordinate gradient"
        .reconstructedStep],
    paperClaim .separationInterpretation .separationEnergyInterpretation
      .intermediate
      [originalPaper "pp. 488-489"
        "offer boundary-layer kinetic-energy loss only as a plausible reason for separation"],
    paperClaim .separationScope .separationThresholdScope .intermediate
      [originalPaper "p. 488"
        "state adverse pressure rise as necessary while deferring the required quantitative magnitude"],
    paperClaim .separationResult .establishedSeparationResult
      .mainConclusion
      [originalPaper "pp. 487-489"
        "establish separation and its actual flow-oriented necessary pressure increase while preserving the missing quantitative threshold, absence of sufficiency, and interpretive status"
        .normalizedStatement],

    paperClaim .coupledLimitCalculation
      .coupledDescriptionAndLimitCalculation .intermediate
      [originalPaper "pp. 488-489"
        "split the process into mutually coupled free-fluid and boundary-layer descriptions and pass to zero layer thickness while retaining the selected flow figure"
        .reconstructedStep],
    paperClaim .coupledLimitResult .establishedCoupledDescriptionAndLimit
      .mainConclusion
      [originalPaper "pp. 488-489"
        "retain the selected singular-limit flow pattern without identifying it with the Dirichlet inviscid solution or with total-description equivalence"
        .normalizedStatement],

    paperClaim .visualizationSetup .visualizationSetup .setupPremise
      [originalPaper "p. 490 and Fig. 10"
        "prepare the recirculating water channel, screens, test body, and iron-mica visualization records"],
    paperClaim .visualizationCalculation
      .qualitativeVisualizationCalculation .intermediate
      [originalPaper "pp. 489-491, Figs. 3-10, and photographs 1-10"
        "compare obstacle, curved-channel, and cylinder separation patterns with the theory"
        .reconstructedStep],
    paperClaim .visualizationScope .visualizationScopeAssessment
      .intermediate
      [originalPaper "p. 489"
        "explicitly deny quantitative-accuracy status to the drawn streamline results"],
    paperClaim .visualizationResult .establishedQualitativeVisualization
      .evidence
      [originalPaper "pp. 489-491 and photographs 1-10"
        "establish the qualitative visualization record with its accuracy limitation"
        .normalizedStatement],
    paperClaim .visualizationEvidence .visualizationEvidenceAssessment
      .intermediate
      [originalPaper "p. 490"
        "undertake the experiments for comparison with the theory"
        .reconstructedStep],
    paperClaim .visualizationSupport .visualizationModelSupport .evidence
      [originalPaper "pp. 490-491"
        "treat the observed separation patterns as support for the boundary-layer model"
        .normalizedStatement],

    paperClaim .suctionObservation .controlledSuctionObservation
      .intermediate
      [originalPaper "p. 491 and photographs 11-12"
        "intercept one cylinder boundary layer by slot suction, remove only a vanishingly small water fraction, suppress the corresponding cylinder separation, and observe separation at the widening outer wall"
        .reconstructedStep],
    paperClaim .suctionMediation .suctionMediation .intermediate
      [originalPaper "p. 491"
        "identify the intercepted transition layer as the mediator of the suppressed separation"
        .reconstructedStep],
    paperClaim .suctionExplanationBridge .suctionExplanationBridge
      .intermediate
      [originalPaper "p. 491"
        "infer that removing the layer removes its separation effect and use the adverse-pressure mechanism to explain the relocated separation"
        .reconstructedStep],
    paperClaim .suctionResult .establishedSuctionIntervention .mainConclusion
      [originalPaper "p. 491 and photographs 11-12"
        "establish the paper's performed targeted intervention and causal-mechanistic conclusion"
        .normalizedStatement],
    paperClaim .suctionEvidence .suctionEvidenceAssessment .intermediate
      [originalPaper "p. 491"
        "compare the suction-modified record with the coupled boundary-layer and global-inviscid accounts"
        .reconstructedStep],
    paperClaim .suctionDiscrimination .suctionModelDiscrimination .evidence
      [originalPaper "p. 491"
        "use the targeted record to discriminate the coupled boundary-layer account from a no-boundary-effect global inviscid account"
        .normalizedStatement],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "pp. 484-491"
        "assemble the independent regime, vorticity, reduction, drag, separation, limit, visualization, and intervention routes"
        .reconstructedStep],
    paperClaim .epistemicScope .epistemicScopeAssessment .intermediate
      [originalPaper "pp. 488-491"
        "retain the established qualitative mechanism together with the deferred pressure threshold and nonquantitative drawings"
        .normalizedStatement],
    paperClaim .qualifiedResult .qualifiedCompletePaperResult .mainConclusion
      [originalPaper "pp. 484-491"
        "assemble the complete boundary-layer argument without globalizing the approximation or erasing its open quantitative obligations"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSmallViscositySetup, premises := [],
      conclusion := .smallViscositySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRegimeCalculation,
      premises := [], conclusion := .regimeCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveRegimeSplit,
      premises := [.smallViscositySetup, .regimeCalculation],
      conclusion := .regimeSplit, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyVorticityCalculation, premises := [],
      conclusion := .vorticityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVorticityResult,
      premises := [.regimeSplit, .vorticityCalculation],
      conclusion := .vorticityResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .retainBoundaryReductionScope, premises := [],
      conclusion := .boundaryReductionScope, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBoundaryReduction,
      premises := [],
      conclusion := .boundaryReductionCalculation,
      inference := .reduction, justification := .controlledApproximation },
    { id := .deriveBoundaryReduction,
      premises := [.regimeSplit, .boundaryReductionScope,
        .boundaryReductionCalculation],
      conclusion := .boundaryReduction, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .retainBoundaryEquationFormula,
      premises := [.boundaryReduction],
      conclusion := .boundaryEquationFormula,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyFlatPlateCalculation, premises := [],
      conclusion := .flatPlateCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFlatPlateResult,
      premises := [.boundaryReduction, .flatPlateCalculation],
      conclusion := .flatPlateResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplySeparationCalculation,
      premises := [],
      conclusion := .separationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDirectedPressureRise,
      premises := [.boundaryReduction, .vorticityResult,
        .separationCalculation],
      conclusion := .directedPressureRise,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSeparationInterpretation,
      premises := [],
      conclusion := .separationInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainSeparationScope, premises := [],
      conclusion := .separationScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveSeparationResult,
      premises := [.boundaryReduction, .vorticityResult,
        .separationCalculation, .directedPressureRise,
        .separationInterpretation, .separationScope],
      conclusion := .separationResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .supplyCoupledLimitCalculation,
      premises := [], conclusion := .coupledLimitCalculation,
      inference := .deformation, justification := .deformationArgument },
    { id := .deriveCoupledLimitResult,
      premises := [.separationResult, .coupledLimitCalculation],
      conclusion := .coupledLimitResult, inference := .transport,
      justification := .logicalRule },

    { id := .stateVisualizationSetup, premises := [],
      conclusion := .visualizationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyVisualizationCalculation,
      premises := [],
      conclusion := .visualizationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainVisualizationScope,
      premises := [], conclusion := .visualizationScope,
      inference := .obstruction,
      justification := .interpretiveInference },
    { id := .deriveVisualizationResult,
      premises := [.coupledLimitResult, .visualizationSetup,
        .visualizationCalculation, .visualizationScope],
      conclusion := .visualizationResult, inference := .evidentialSupport,
      justification := .logicalRule },
    { id := .supplyVisualizationEvidence,
      premises := [], conclusion := .visualizationEvidence,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveVisualizationSupport,
      premises := [.visualizationResult, .visualizationEvidence],
      conclusion := .visualizationSupport, inference := .evidentialSupport,
      justification := .logicalRule },

    { id := .supplySuctionObservation,
      premises := [], conclusion := .suctionObservation,
      inference := .computation, justification := .paperDerivation },
    { id := .stateSuctionMediation,
      premises := [], conclusion := .suctionMediation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateSuctionExplanationBridge,
      premises := [],
      conclusion := .suctionExplanationBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSuctionResult,
      premises := [.suctionObservation, .suctionMediation,
        .suctionExplanationBridge],
      conclusion := .suctionResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplySuctionEvidence, premises := [],
      conclusion := .suctionEvidence, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSuctionDiscrimination,
      premises := [.suctionResult, .suctionEvidence],
      conclusion := .suctionDiscrimination,
      inference := .evidentialSupport, justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.regimeSplit, .vorticityResult, .boundaryReduction,
        .flatPlateResult, .separationResult, .coupledLimitResult,
        .visualizationResult, .suctionResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .retainEpistemicScope, premises := [],
      conclusion := .epistemicScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveQualifiedResult,
      premises := [.completeResult, .epistemicScope],
      conclusion := .qualifiedResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSmallViscositySetup =>
      [originalPaper "pp. 484-485" "state the viscous-flow problem and regime"]
  | .supplyRegimeCalculation =>
      [originalPaper "p. 485" "restrict neglect of viscosity by region and accumulated effect" .reconstructedStep]
  | .deriveRegimeSplit =>
      [originalPaper "p. 485" "derive the bulk versus boundary validity split"]
  | .supplyVorticityCalculation =>
      [originalPaper "pp. 485-486" "calculate boundary vorticity and cyclic accumulation" .reconstructedStep]
  | .deriveVorticityResult =>
      [originalPaper "pp. 485-486" "retain the qualified vorticity result"]
  | .retainBoundaryReductionScope =>
      [originalPaper "p. 486" "retain the not-too-long wall-path scope"]
  | .supplyBoundaryReduction =>
      [originalPaper "pp. 486-487" "perform the systematic boundary-layer omissions" .reconstructedStep]
  | .deriveBoundaryReduction =>
      [originalPaper "pp. 486-487" "establish the reduced boundary equations"]
  | .retainBoundaryEquationFormula =>
      [originalPaper "p. 487"
        "retain the displayed steady planar momentum and continuity equations"]
  | .supplyFlatPlateCalculation =>
      [originalPaper "p. 487" "supply the similarity and numerical drag calculation" .reconstructedStep]
  | .deriveFlatPlateResult =>
      [originalPaper "p. 487" "establish the flat-plate result"]
  | .supplySeparationCalculation =>
      [originalPaper "pp. 487-488" "calculate separation and emitted-vorticity consequences" .reconstructedStep]
  | .deriveDirectedPressureRise =>
      [originalPaper "p. 488"
        "derive actual pressure increase along the selected outer-flow direction before the completed separation result"
        .reconstructedStep]
  | .stateSeparationInterpretation =>
      [originalPaper "pp. 488-489" "retain the kinetic-energy account only as a plausible interpretation" .reconstructedStep]
  | .retainSeparationScope =>
      [originalPaper "p. 488" "retain the deferred adverse-pressure threshold"]
  | .deriveSeparationResult =>
      [originalPaper "pp. 487-489" "establish the qualified separation route"]
  | .supplyCoupledLimitCalculation =>
      [originalPaper "pp. 488-489" "supply the mutually coupled description and selected limit bridge" .reconstructedStep]
  | .deriveCoupledLimitResult =>
      [originalPaper "pp. 488-489" "establish the retained selected flow figure"]
  | .stateVisualizationSetup =>
      [originalPaper "p. 490" "state the water-channel visualization apparatus"]
  | .supplyVisualizationCalculation =>
      [originalPaper "pp. 489-491" "compare the visualized flows with the theory" .reconstructedStep]
  | .retainVisualizationScope =>
      [originalPaper "p. 489" "withhold quantitative accuracy from the drawings"]
  | .deriveVisualizationResult =>
      [originalPaper "pp. 489-491" "establish the qualitative record"]
  | .supplyVisualizationEvidence =>
      [originalPaper "p. 490" "interpret the experiments as comparison with theory" .reconstructedStep]
  | .deriveVisualizationSupport =>
      [originalPaper "pp. 490-491" "derive model-level support"]
  | .supplySuctionObservation =>
      [originalPaper "p. 491" "supply the slotted-cylinder intervention record" .reconstructedStep]
  | .stateSuctionMediation =>
      [originalPaper "p. 491" "identify the boundary layer as mediator" .reconstructedStep]
  | .stateSuctionExplanationBridge =>
      [originalPaper "p. 491" "state the paper's effect-removal and relocation explanation" .reconstructedStep]
  | .deriveSuctionResult =>
      [originalPaper "p. 491"
        "derive performed controlled influence and the mediated causal-mechanistic result"]
  | .supplySuctionEvidence =>
      [originalPaper "p. 491" "assess the suction record against the two models" .reconstructedStep]
  | .deriveSuctionDiscrimination =>
      [originalPaper "p. 491" "derive model discrimination"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 484-491" "assemble all substantive routes" .reconstructedStep]
  | .retainEpistemicScope =>
      [originalPaper "pp. 488-491" "retain open quantitative obligations"]
  | .deriveQualifiedResult =>
      [originalPaper "pp. 484-491" "derive the complete qualified assessment"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def regimeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .smallViscosityRegime, kind := .bulkBoundaryRegimeSplit,
    dependsOn := [],
    steps := [.stateSmallViscositySetup, .supplyRegimeCalculation,
      .deriveRegimeSplit],
    outputs := [.regimeSplit] }

def vorticityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryVorticity, kind := .boundaryOriginAndCyclicAccumulation,
    dependsOn := [.smallViscosityRegime],
    steps := [.supplyVorticityCalculation, .deriveVorticityResult],
    outputs := [.vorticityResult] }

def boundaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryLayerReduction, kind := .thinLayerEquationReduction,
    dependsOn := [.smallViscosityRegime],
    steps := [.retainBoundaryReductionScope, .supplyBoundaryReduction,
      .deriveBoundaryReduction, .retainBoundaryEquationFormula],
    outputs := [.boundaryEquationFormula, .boundaryReduction] }

def flatPlateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .flatPlateDrag, kind := .similarityAndNumericalDrag,
    dependsOn := [.boundaryLayerReduction],
    steps := [.supplyFlatPlateCalculation, .deriveFlatPlateResult],
    outputs := [.flatPlateResult] }

def separationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .flowSeparation, kind := .adversePressureSeparation,
    dependsOn := [.boundaryLayerReduction, .boundaryVorticity],
    steps := [.supplySeparationCalculation, .deriveDirectedPressureRise,
      .stateSeparationInterpretation, .retainSeparationScope,
      .deriveSeparationResult],
    outputs := [.separationResult, .separationInterpretation,
      .separationScope] }

def coupledRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coupledSingularLimit,
    kind := .mutuallyCoupledDescriptionsAndSelectedLimit,
    dependsOn := [.flowSeparation],
    steps := [.supplyCoupledLimitCalculation, .deriveCoupledLimitResult],
    outputs := [.coupledLimitResult] }

def visualizationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualitativeVisualization, kind := .waterChannelQualitativeEvidence,
    dependsOn := [.coupledSingularLimit],
    steps := [.stateVisualizationSetup, .supplyVisualizationCalculation,
      .retainVisualizationScope, .deriveVisualizationResult,
      .supplyVisualizationEvidence, .deriveVisualizationSupport],
    outputs := [.visualizationResult, .visualizationSupport,
      .visualizationScope] }

def suctionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .suctionIntervention, kind := .targetedLayerInterception,
    dependsOn := [],
    steps := [.supplySuctionObservation, .stateSuctionMediation,
      .stateSuctionExplanationBridge, .deriveSuctionResult,
      .supplySuctionEvidence, .deriveSuctionDiscrimination],
    outputs := [.suctionResult, .suctionDiscrimination] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .qualifiedBoundaryLayerAssessment,
    dependsOn := [.smallViscosityRegime, .boundaryVorticity,
      .boundaryLayerReduction, .flatPlateDrag, .flowSeparation,
      .coupledSingularLimit, .qualitativeVisualization, .suctionIntervention],
    steps := [.assembleCompleteResult, .retainEpistemicScope,
      .deriveQualifiedResult],
    outputs := [.qualifiedResult, .completeResult, .epistemicScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [regimeRoute, vorticityRoute, boundaryRoute, flatPlateRoute,
    separationRoute, coupledRoute, visualizationRoute, suctionRoute,
    completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Prandtl small-viscosity boundary-layer argument (1904)"
    sources :=
      [originalPaper "pp. 484-491"
        "complete original German proceedings paper; the separately bound photographic plate is retained in the official NACA translation"]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem boundary_layer_route_exposes_steady_planar_equation_formula :
    boundaryRoute.steps =
        [.retainBoundaryReductionScope, .supplyBoundaryReduction,
          .deriveBoundaryReduction, .retainBoundaryEquationFormula] /\
      boundaryRoute.outputs =
        [.boundaryEquationFormula, .boundaryReduction] /\
      argument.stepRule? .retainBoundaryEquationFormula =
        some ([.boundaryReduction], .boundaryEquationFormula) := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    regimeRoute.dependsOn = [] ∧
      vorticityRoute.dependsOn = [.smallViscosityRegime] ∧
      boundaryRoute.dependsOn = [.smallViscosityRegime] ∧
      flatPlateRoute.dependsOn = [.boundaryLayerReduction] ∧
      separationRoute.dependsOn =
        [.boundaryLayerReduction, .boundaryVorticity] ∧
      coupledRoute.dependsOn = [.flowSeparation] ∧
      visualizationRoute.dependsOn = [.coupledSingularLimit] ∧
      suctionRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.smallViscosityRegime, .boundaryVorticity,
          .boundaryLayerReduction, .flatPlateDrag, .flowSeparation,
          .coupledSingularLimit, .qualitativeVisualization,
          .suctionIntervention] := by
  native_decide

theorem small_viscosity_setup_is_independent_hypothesis :
    argument.stepRule? .stateSmallViscositySetup =
      some ([], .smallViscositySetup) := by
  decide

-- These implication-shaped paper contracts are applied by later result
-- steps; declaring the contracts is not itself a consequence of their inputs.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyRegimeCalculation =
        some ([], .regimeCalculation) ∧
      argument.stepRule? .supplyVorticityCalculation =
        some ([], .vorticityCalculation) ∧
      argument.stepRule? .supplyBoundaryReduction =
        some ([], .boundaryReductionCalculation) ∧
      argument.stepRule? .supplyFlatPlateCalculation =
        some ([], .flatPlateCalculation) ∧
      argument.stepRule? .supplySeparationCalculation =
        some ([], .separationCalculation) ∧
      argument.stepRule? .supplyCoupledLimitCalculation =
        some ([], .coupledLimitCalculation) := by
  decide

theorem interpretation_scope_and_visualization_inputs_are_independent_hypotheses :
    argument.stepRule? .stateSeparationInterpretation =
        some ([], .separationInterpretation) ∧
      argument.stepRule? .retainSeparationScope =
        some ([], .separationScope) ∧
      argument.stepRule? .stateVisualizationSetup =
        some ([], .visualizationSetup) ∧
      argument.stepRule? .supplyVisualizationCalculation =
        some ([], .visualizationCalculation) ∧
      argument.stepRule? .retainVisualizationScope =
        some ([], .visualizationScope) ∧
      argument.stepRule? .supplyVisualizationEvidence =
        some ([], .visualizationEvidence) := by
  decide

theorem suction_and_completion_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .supplySuctionObservation =
        some ([], .suctionObservation) ∧
      argument.stepRule? .stateSuctionMediation =
        some ([], .suctionMediation) ∧
      argument.stepRule? .stateSuctionExplanationBridge =
        some ([], .suctionExplanationBridge) ∧
      argument.stepRule? .supplySuctionEvidence =
        some ([], .suctionEvidence) ∧
      argument.stepRule? .retainEpistemicScope =
        some ([], .epistemicScope) := by
  decide

theorem suction_route_is_independent_of_qualitative_visualization :
    suctionRoute.dependsOn = [] ∧
      argument.stepRule? .supplySuctionObservation =
        some ([], .suctionObservation) ∧
      argument.stepRule? .deriveSuctionResult =
        some
          ([.suctionObservation, .suctionMediation,
            .suctionExplanationBridge], .suctionResult) := by
  decide

theorem boundary_reduction_forks_from_regime_before_vorticity_rejoins :
    boundaryRoute.dependsOn = [.smallViscosityRegime] ∧
      separationRoute.dependsOn =
        [.boundaryLayerReduction, .boundaryVorticity] ∧
      argument.stepRule? .retainBoundaryReductionScope =
        some ([], .boundaryReductionScope) ∧
      argument.stepRule? .supplyBoundaryReduction =
        some ([], .boundaryReductionCalculation) ∧
      argument.stepRule? .deriveBoundaryReduction =
        some
          ([.regimeSplit, .boundaryReductionScope,
            .boundaryReductionCalculation],
            .boundaryReduction) ∧
      argument.stepRule? .supplySeparationCalculation =
        some ([], .separationCalculation) ∧
      argument.stepRule? .deriveDirectedPressureRise =
        some
          ([.boundaryReduction, .vorticityResult,
            .separationCalculation], .directedPressureRise) ∧
      argument.stepRule? .deriveSeparationResult =
        some
          ([.boundaryReduction, .vorticityResult,
            .separationCalculation, .directedPressureRise,
            .separationInterpretation, .separationScope],
            .separationResult) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveRegimeSplit =
        some
          ([.smallViscositySetup, .regimeCalculation], .regimeSplit) ∧
      argument.stepRule? .deriveVorticityResult =
        some ([.regimeSplit, .vorticityCalculation], .vorticityResult) ∧
      argument.stepRule? .deriveBoundaryReduction =
        some
          ([.regimeSplit, .boundaryReductionScope,
            .boundaryReductionCalculation],
            .boundaryReduction) ∧
      argument.stepRule? .deriveFlatPlateResult =
        some
          ([.boundaryReduction, .flatPlateCalculation], .flatPlateResult) ∧
      argument.stepRule? .deriveSeparationResult =
        some
          ([.boundaryReduction, .vorticityResult,
            .separationCalculation, .directedPressureRise,
            .separationInterpretation, .separationScope],
            .separationResult) ∧
      argument.stepRule? .deriveCoupledLimitResult =
        some
          ([.separationResult, .coupledLimitCalculation],
            .coupledLimitResult) ∧
      argument.stepRule? .deriveVisualizationResult =
        some
          ([.coupledLimitResult, .visualizationSetup,
            .visualizationCalculation, .visualizationScope],
            .visualizationResult) ∧
      argument.stepRule? .deriveVisualizationSupport =
        some
          ([.visualizationResult, .visualizationEvidence],
            .visualizationSupport) ∧
      argument.stepRule? .deriveSuctionResult =
        some
          ([.suctionObservation, .suctionMediation,
            .suctionExplanationBridge],
            .suctionResult) ∧
      argument.stepRule? .deriveSuctionDiscrimination =
        some
          ([.suctionResult, .suctionEvidence], .suctionDiscrimination) ∧
      argument.stepRule? .assembleCompleteResult =
        some
          ([.regimeSplit, .vorticityResult, .boundaryReduction,
            .flatPlateResult, .separationResult, .coupledLimitResult,
            .visualizationResult, .suctionResult],
            .completeResult) ∧
      argument.stepRule? .deriveQualifiedResult =
        some ([.completeResult, .epistemicScope], .qualifiedResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .vorticityResult .deriveRegimeSplit ∧
      argument.ClaimReliesOnStep
        .boundaryReduction .deriveRegimeSplit ∧
      argument.ClaimReliesOnStep
        .boundaryReduction .retainBoundaryReductionScope ∧
      argument.ClaimReliesOnStep
        .flatPlateResult .deriveBoundaryReduction ∧
      argument.ClaimReliesOnStep
        .separationResult .deriveBoundaryReduction ∧
      argument.ClaimReliesOnStep
        .separationResult .deriveVorticityResult ∧
      argument.ClaimReliesOnStep
        .coupledLimitResult .deriveSeparationResult ∧
      argument.ClaimReliesOnStep
        .visualizationResult .deriveCoupledLimitResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSuctionResult ∧
      argument.ClaimReliesOnStep
        .qualifiedResult .assembleCompleteResult := by
  decide

theorem regime_result_retains_physics_and_controlled_approximation :
    argument.ClaimReliesOnJustification
        .regimeSplit .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .regimeSplit .controlledApproximation := by
  decide

theorem separation_result_retains_derivation_interpretation_and_open_scope :
    argument.ClaimReliesOnJustification
        .separationResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
          .separationResult .interpretiveInference ∧
        argument.ClaimReliesOnJustification
          .separationResult .openObligation := by
  decide

theorem suction_result_retains_observation_and_interpretive_mediation :
    argument.ClaimReliesOnJustification
        .suctionResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
        .suctionResult .interpretiveInference := by
  decide

theorem qualified_result_retains_approximation_deformation_interpretation_and_open_scope :
    argument.ClaimReliesOnJustification
        .qualifiedResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
          .qualifiedResult .deformationArgument ∧
        argument.ClaimReliesOnJustification
            .qualifiedResult .interpretiveInference ∧
          argument.ClaimReliesOnJustification
            .qualifiedResult .openObligation := by
  decide

end PhysicsLogic.Papers.Prandtl1904
