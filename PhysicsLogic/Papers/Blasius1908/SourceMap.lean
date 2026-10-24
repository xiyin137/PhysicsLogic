import PhysicsLogic.Logic.Route

/-!
# Blasius 1908 Source Map

Auxiliary provenance, paper order, and epistemic classification for Blasius's
boundary-layer argument. Proposition-valued physics lives in
`PhysicsLogic.Papers.Blasius1908`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Blasius1908

open PhysicsLogic.Logic

inductive Atom where
  | problemSetup
  | inheritedSmallFrictionCalculation
  | establishedSmallFrictionProgram
  | thinLayerReductionCalculation
  | establishedThinLayerReduction
  | separationMechanismCalculation
  | separationMechanismScope
  | establishedSeparationMechanism
  | flatPlateSetup
  | similarityReductionCalculation
  | establishedFlatPlateSimilarity
  | printedFlatPlateBoundaryValueProblem
  | profileMatchingCalculation
  | flatPlateDragCalculation
  | printedFlatPlateDragFormula
  | flatPlateScope
  | establishedFlatPlateResult
  | steadySeparationCalculation
  | steadySeparationScope
  | establishedSteadySeparation
  | impulsiveStartCalculation
  | impulsiveStartScope
  | establishedImpulsiveStart
  | acceleratedStartCalculation
  | acceleratedApproximationAssessment
  | seriesConvergenceNonclaim
  | acceleratedStartScope
  | establishedAcceleratedStart
  | cylinderApplicationCalculation
  | cylinderApplicationScope
  | establishedCylinderApplications
  | completePaperResult
  | epistemicScopeAssessment
  | qualifiedCompletePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | problem
  | inheritedCalculation
  | programResult
  | reductionCalculation
  | reductionResult
  | mechanismCalculation
  | mechanismScope
  | mechanismResult
  | plateSetup
  | similarityCalculation
  | similarityResult
  | similarityFormula
  | matchingCalculation
  | dragCalculation
  | dragFormula
  | plateScope
  | plateResult
  | steadyCalculation
  | steadyScope
  | steadyResult
  | impulsiveCalculation
  | impulsiveScope
  | impulsiveResult
  | acceleratedCalculation
  | accelerationAssessment
  | convergenceScope
  | acceleratedScope
  | acceleratedResult
  | cylinderCalculation
  | cylinderScope
  | cylinderResult
  | completeResult
  | epistemicScope
  | qualifiedResult
deriving DecidableEq, Repr

inductive StepId where
  | stateProblem
  | supplyInheritedCalculation
  | deriveProgramResult
  | supplyReductionCalculation
  | deriveReductionResult
  | supplyMechanismCalculation
  | retainMechanismScope
  | deriveMechanismResult
  | statePlateSetup
  | supplySimilarityCalculation
  | deriveSimilarityResult
  | deriveSimilarityFormula
  | supplyMatchingCalculation
  | supplyDragCalculation
  | deriveDragFormula
  | retainPlateScope
  | derivePlateResult
  | supplySteadyCalculation
  | retainSteadyScope
  | deriveSteadyResult
  | supplyImpulsiveCalculation
  | retainImpulsiveScope
  | deriveImpulsiveResult
  | supplyAcceleratedCalculation
  | assessAcceleratedApproximation
  | retainSeriesConvergenceScope
  | assembleAcceleratedScope
  | deriveAcceleratedResult
  | supplyCylinderCalculation
  | retainCylinderScope
  | deriveCylinderResult
  | assembleCompleteResult
  | retainEpistemicScope
  | deriveQualifiedResult
deriving DecidableEq, Repr

inductive RouteId where
  | smallFrictionProgram
  | thinLayerReduction
  | separationMechanism
  | flatPlateSimilarity
  | flatPlateDrag
  | steadySeparation
  | impulsiveStart
  | acceleratedStart
  | cylinderApplications
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | importedSmallFrictionProgram
  | thinLayerEquationReduction
  | qualitativeSeparationExplanation
  | mechanicalSimilarityReduction
  | matchedProfileAndDrag
  | truncatedSteadySeparation
  | impulsiveOnsetExpansion
  | correctedAcceleratedOnset
  | circularCylinderApplications
  | completeScopedAssessment
deriving DecidableEq, Repr

def originalText
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. Blasius, Grenzschichten in Fluessigkeiten mit kleiner Reibung, Teubner dissertation (1907), published in Zeitschrift fuer Mathematik und Physik 56 (1908), pp. 1-37"
    locator := "Original printed " ++ pages ++ ": " ++ description
    relation := relation }

def translationText
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. Blasius, The Boundary Layers in Fluids with Little Friction, NACA Technical Memorandum 1256 (1950)"
    locator := "NACA translation " ++ pages ++ ": " ++ description
    relation := relation }

def sourcePair
    (originalPages translationPages description : String)
    (relation : SourceRelation := .directStatement) : List SourceRef :=
  [originalText originalPages description relation,
    translationText translationPages description relation]

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .problem .problemSetup .setupPremise
      (sourcePair "pp. 1-2, Introduction secs. 1-2"
        "pp. 1-2, Introduction secs. 1-2"
        "separate potential-theory failures from Helmholtz's nonanalytic zero-pressure jet boundary and the nonzero variable physical boundary pressure, then assume little friction"),
    paperClaim .inheritedCalculation .inheritedSmallFrictionCalculation
      .intermediate
      (sourcePair "p. 2, Introduction secs. 1-2"
        "p. 2, Introduction secs. 1-2"
        "import Prandtl's simplified equations and retain separation and global flow transformation at arbitrarily small friction"
        .reconstructedStep),
    paperClaim .programResult .establishedSmallFrictionProgram .mainConclusion
      (sourcePair "pp. 1-2, Introduction secs. 1-2"
        "pp. 1-2, Introduction secs. 1-2"
        "assemble the failed complete-potential description with the imported small-friction program"
        .reconstructedStep),

    paperClaim .reductionCalculation .thinLayerReductionCalculation
      .intermediate
      (sourcePair "pp. 2-4, Introduction sec. 2"
        "pp. 2-4, Introduction sec. 2"
        "perform order counting, retain curvature in normal momentum, neglect transverse pressure variation, obtain the reduced equations, and impose zero tangential and normal wall velocity together with recovery of the selected outer tangential velocity"
        .reconstructedStep),
    paperClaim .reductionResult .establishedThinLayerReduction .mainConclusion
      (sourcePair "pp. 2-4, Introduction sec. 2"
        "pp. 2-4, Introduction sec. 2"
        "establish the thin-layer mechanics with the printed conditions u(x,0)=0, v(x,0)=0, and u(x,infinity)=U(x)"
        .reconstructedStep),

    paperClaim .mechanismCalculation .separationMechanismCalculation
      .intermediate
      (sourcePair "pp. 4-6, Introduction sec. 3"
        "pp. 4-5, Introduction sec. 3"
        "derive actual pressure rise along the outer-flow direction, an opposite-sign near-wall velocity sample, and the printed one-sided wall derivative du/dy = 0"
        .reconstructedStep),
    paperClaim .mechanismScope .separationMechanismScope .intermediate
      (sourcePair "p. 6, end Introduction sec. 3"
        "p. 5, end Introduction sec. 3"
        "warn that displacement and wake feedback invalidate quantitative prescribed-potential pressure and require measured pressure data"
        .normalizedStatement),
    paperClaim .mechanismResult .establishedSeparationMechanism
      .mainConclusion
      (sourcePair "pp. 4-6, Introduction sec. 3"
        "pp. 4-5, Introduction sec. 3"
        "retain flow-directed adverse pressure, actual reverse-flow velocity, and zero wall-normal velocity derivative without asserting quantitative pressure sufficiency"
        .reconstructedStep),

    paperClaim .plateSetup .flatPlateSetup .setupPremise
      (sourcePair "p. 6, Part I opening"
        "p. 6, Part I opening"
        "choose a streamwise flat plate with zero pressure gradient and no expected separation"),
    paperClaim .similarityCalculation .similarityReductionCalculation
      .intermediate
      (sourcePair "pp. 6-8, Part I secs. 1-2"
        "pp. 6-8, Part I secs. 1-2"
        "select the physical flow represented by the one-half-normalized similarity ansatz, with positive parameters, one-sided regularity, the reduced momentum equation, wall adherence, and constant outer matching"
        .reconstructedStep),
    paperClaim .similarityResult .establishedFlatPlateSimilarity
      .mainConclusion
      (sourcePair "pp. 6-8, Part I secs. 1-2"
        "pp. 6-8, Part I secs. 1-2"
        "derive actual stream-function identities, continuity, weighted similarity, and the original profile boundary-value problem from the selected physical fields; equation covariance alone does not select a solution"
        .reconstructedStep),
    paperClaim .similarityFormula .printedFlatPlateBoundaryValueProblem
      .intermediate
      (sourcePair "p. 8, Part I sec. 1"
        "p. 8, Part I sec. 1"
        "retain zeta zeta-second = minus zeta-third with zero wall value, zero wall slope, and far-field slope two"),

    paperClaim .matchingCalculation .profileMatchingCalculation .intermediate
      (sourcePair "pp. 7-15, Part I secs. 2-8"
        "pp. 8-18, Part I secs. 2-8"
        "calculate near-wall and far-field expansions, match them, bound the error, and bracket the profile constant"
        .reconstructedStep),
    paperClaim .dragCalculation .flatPlateDragCalculation .intermediate
      (sourcePair "p. 15, Part I sec. 9"
        "p. 18, Part I sec. 9"
        "retain the source-claimed numerical bracket, identify alpha with the actual second profile derivative at the wall, and derive viscous wall stress and its one-face integral before the rounded two-face report"
        .reconstructedStep),
    paperClaim .dragFormula .printedFlatPlateDragFormula .intermediate
      (sourcePair "p. 15, Part I sec. 9"
        "p. 18, Part I sec. 9"
        "retain the source-claimed alpha bracket, actual wall stress, computed one-face integral, and separate rounded report for two identically loaded faces"),
    paperClaim .plateScope .flatPlateScope .intermediate
      (sourcePair "pp. 13-15, Part I secs. 8-9"
        "pp. 17-18, Part I secs. 8-9"
        "state a bounded decimal result with explicit uncertainty rather than a modern exact constant"
        .normalizedStatement),
    paperClaim .plateResult .establishedFlatPlateResult .mainConclusion
      (sourcePair "pp. 6-15, Part I"
        "pp. 6-18, Part I"
        "join similarity, matched expansions, error control, bounded numerical input, and plate drag"
        .reconstructedStep),

    paperClaim .steadyCalculation .steadySeparationCalculation .intermediate
      (sourcePair "pp. 15-21, Part II secs. 1-8"
        "pp. 19-28, Part II secs. 1-8"
        "truncate the outer velocity expansion, calculate profile coefficients, impose zero wall shear, and locate separation after the pressure minimum"
        .reconstructedStep),
    paperClaim .steadyScope .steadySeparationScope .intermediate
      (sourcePair "pp. 17, 20-21, Part II secs. 1, 7-8"
        "pp. 21, 27-28, Part II secs. 1, 7-8"
        "qualify the two-term truncation as not quantitatively exact and the departure-angle calculation as considerably uncertain"
        .normalizedStatement),
    paperClaim .steadyResult .establishedSteadySeparation .mainConclusion
      (sourcePair "pp. 15-21, Part II"
        "pp. 19-28, Part II"
        "establish a qualified steady-separation calculation from the local pressure expansion"
        .reconstructedStep),

    paperClaim .impulsiveCalculation .impulsiveStartCalculation .intermediate
      (sourcePair "pp. 22-27, Part III"
        "pp. 28-36, Part III"
        "start from potential flow, calculate diffusion first and convective corrections next, and derive an onset-time condition"
        .reconstructedStep),
    paperClaim .impulsiveScope .impulsiveStartScope .intermediate
      (sourcePair "p. 22, Part III sec. 1"
        "p. 28, Part III sec. 1"
        "restrict the thin-layer equations to the beginning of separation rather than the developed separated region"
        .normalizedStatement),
    paperClaim .impulsiveResult .establishedImpulsiveStart .mainConclusion
      (sourcePair "pp. 22-27, Part III"
        "pp. 28-36, Part III"
        "establish the arbitrary-cross-section impulsive onset result with explicit post-onset limitation"
        .reconstructedStep),

    paperClaim .acceleratedCalculation .acceleratedStartCalculation
      .intermediate
      (sourcePair "pp. 28-34, Part IV"
        "pp. 36-49, Part IV"
        "replace the questionable impulse by constant acceleration, calculate the next coefficient with Green's method, and correct the separation zero"
        .reconstructedStep),
    paperClaim .accelerationAssessment .acceleratedApproximationAssessment
      .intermediate
      (sourcePair "p. 34, end Part IV sec. 7"
        "p. 49, end Part IV sec. 7"
        "compare corrected and lower-order onset values and appraise the latter at about ten percent error"
        .normalizedStatement),
    paperClaim .convergenceScope .seriesConvergenceNonclaim .intermediate
      (sourcePair "pp. 28-34, Part IV"
        "pp. 36-49, Part IV"
        "use finite expansions and numerical quadrature without proving convergence of every series"
        .normalizedStatement),
    paperClaim .acceleratedScope .acceleratedStartScope .intermediate
      (sourcePair "p. 34, end Part IV"
        "p. 49, end Part IV"
        "combine the controlled error appraisal with the unproved global convergence obligation"
        .reconstructedStep),
    paperClaim .acceleratedResult .establishedAcceleratedStart .mainConclusion
      (sourcePair "pp. 28-34, Part IV"
        "pp. 36-49, Part IV"
        "establish corrected uniformly accelerated separation onset with bounded epistemic scope"
        .reconstructedStep),

    paperClaim .cylinderCalculation .cylinderApplicationCalculation
      .intermediate
      (sourcePair "pp. 35-37, Part V"
        "pp. 49-57, Part V"
        "apply the steady and unsteady formulas to a circular cylinder, calculate onset travel, resistance components, and a reduced flow figure"
        .reconstructedStep),
    paperClaim .cylinderScope .cylinderApplicationScope .intermediate
      (sourcePair "pp. 35-37, Part V secs. 1-5"
        "pp. 50-57, Part V secs. 1-5"
        "withhold quantitative separation accuracy and distinguish reduced onset independence from thickness, resistance, and figure accuracy"
        .normalizedStatement),
    paperClaim .cylinderResult .establishedCylinderApplications
      .mainConclusion
      (sourcePair "pp. 35-37, Part V"
        "pp. 49-57, Part V"
        "assemble the qualified steady, impulsive, accelerated, resistance, and visualization applications"
        .reconstructedStep),

    paperClaim .completeResult .completePaperResult .intermediate
      (sourcePair "pp. 1-37"
        "pp. 1-57"
        "assemble all independent calculation routes"
        .reconstructedStep),
    paperClaim .epistemicScope .epistemicScopeAssessment .intermediate
      (sourcePair "pp. 1-37, especially pp. 6, 17, 21-22, 34-37"
        "pp. 1-57, especially pp. 5, 21, 28, 49-57"
        "preserve established reduction and qualitative onset while withholding quantitative cylinder, developed-wake, total-convergence, and measured-pressure claims"
        .normalizedStatement),
    paperClaim .qualifiedResult .qualifiedCompletePaperResult .mainConclusion
      (sourcePair "pp. 1-37"
        "pp. 1-57"
        "complete the paper with imported, calculated, approximate, and open obligations still distinguished"
        .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateProblem, premises := [], conclusion := .problem,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyInheritedCalculation, premises := [],
      conclusion := .inheritedCalculation, inference := .reduction,
      justification := .importedResult },
    { id := .deriveProgramResult,
      premises := [.problem, .inheritedCalculation],
      conclusion := .programResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyReductionCalculation, premises := [],
      conclusion := .reductionCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveReductionResult,
      premises := [.programResult, .reductionCalculation],
      conclusion := .reductionResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyMechanismCalculation, premises := [],
      conclusion := .mechanismCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainMechanismScope, premises := [],
      conclusion := .mechanismScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .deriveMechanismResult,
      premises := [.reductionResult, .mechanismCalculation, .mechanismScope],
      conclusion := .mechanismResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .statePlateSetup, premises := [],
      conclusion := .plateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySimilarityCalculation,
      premises := [],
      conclusion := .similarityCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveSimilarityResult,
      premises := [.reductionResult, .plateSetup, .similarityCalculation],
      conclusion := .similarityResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .deriveSimilarityFormula,
      premises := [.similarityResult], conclusion := .similarityFormula,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyMatchingCalculation, premises := [],
      conclusion := .matchingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyDragCalculation, premises := [],
      conclusion := .dragCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDragFormula,
      premises := [.similarityResult, .matchingCalculation, .dragCalculation],
      conclusion := .dragFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPlateScope, premises := [],
      conclusion := .plateScope, inference := .approximation,
      justification := .controlledApproximation },
    { id := .derivePlateResult,
      premises := [.similarityResult, .matchingCalculation, .dragCalculation,
        .dragFormula, .plateScope], conclusion := .plateResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .supplySteadyCalculation, premises := [],
      conclusion := .steadyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainSteadyScope, premises := [],
      conclusion := .steadyScope, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveSteadyResult,
      premises := [.mechanismResult, .steadyCalculation, .steadyScope],
      conclusion := .steadyResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyImpulsiveCalculation, premises := [],
      conclusion := .impulsiveCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainImpulsiveScope, premises := [],
      conclusion := .impulsiveScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .deriveImpulsiveResult,
      premises := [.reductionResult, .impulsiveCalculation, .impulsiveScope],
      conclusion := .impulsiveResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyAcceleratedCalculation, premises := [],
      conclusion := .acceleratedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .assessAcceleratedApproximation,
      premises := [],
      conclusion := .accelerationAssessment, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainSeriesConvergenceScope,
      premises := [], conclusion := .convergenceScope,
      inference := .logicalComposition, justification := .openObligation },
    { id := .assembleAcceleratedScope,
      premises := [.accelerationAssessment, .convergenceScope],
      conclusion := .acceleratedScope, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .deriveAcceleratedResult,
      premises := [.impulsiveResult, .acceleratedCalculation,
        .acceleratedScope], conclusion := .acceleratedResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .supplyCylinderCalculation,
      premises := [],
      conclusion := .cylinderCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainCylinderScope, premises := [],
      conclusion := .cylinderScope, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveCylinderResult,
      premises := [.steadyResult, .impulsiveResult, .acceleratedResult,
        .cylinderCalculation, .cylinderScope],
      conclusion := .cylinderResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.programResult, .reductionResult, .mechanismResult,
        .similarityResult, .plateResult, .steadyResult, .impulsiveResult,
        .acceleratedResult, .cylinderResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .retainEpistemicScope,
      premises := [],
      conclusion := .epistemicScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .deriveQualifiedResult,
      premises := [.completeResult, .epistemicScope],
      conclusion := .qualifiedResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateProblem => sourcePair "pp. 1-2" "pp. 1-2"
      "state the physical failure and small-friction problem"
  | .supplyInheritedCalculation => sourcePair "p. 2" "p. 2"
      "import Prandtl's reduced program and retain the singular global effect"
      .reconstructedStep
  | .deriveProgramResult => sourcePair "pp. 1-2" "pp. 1-2"
      "assemble the small-friction program" .reconstructedStep
  | .supplyReductionCalculation => sourcePair "pp. 2-4" "pp. 2-4"
      "perform the boundary-layer order reduction" .reconstructedStep
  | .deriveReductionResult => sourcePair "pp. 2-4" "pp. 2-4"
      "establish the reduced layer mechanics" .reconstructedStep
  | .supplyMechanismCalculation => sourcePair "pp. 4-6" "pp. 4-5"
      "derive the adverse-pressure separation mechanism" .reconstructedStep
  | .retainMechanismScope => sourcePair "p. 6" "p. 5"
      "retain pressure-feedback and missing-measurement limits"
  | .deriveMechanismResult => sourcePair "pp. 4-6" "pp. 4-5"
      "assemble the qualified mechanism" .reconstructedStep
  | .statePlateSetup => sourcePair "p. 6" "p. 6"
      "select the zero-pressure-gradient flat plate"
  | .supplySimilarityCalculation => sourcePair "pp. 6-7" "pp. 6-8"
      "reduce the flat-plate equations by similarity" .reconstructedStep
  | .deriveSimilarityResult => sourcePair "pp. 6-7" "pp. 6-8"
      "establish the similarity problem" .reconstructedStep
  | .deriveSimilarityFormula => sourcePair "p. 8" "p. 8"
      "retain the printed flat-plate boundary-value problem"
  | .supplyMatchingCalculation => sourcePair "pp. 7-15" "pp. 8-18"
      "match series and bound the profile constant" .reconstructedStep
  | .supplyDragCalculation => sourcePair "p. 15" "p. 18"
      "calculate two-sided plate drag" .reconstructedStep
  | .deriveDragFormula => sourcePair "p. 15" "p. 18"
      "retain wall stress, one-face integral, coefficient bracket, and rounded drag"
  | .retainPlateScope => sourcePair "pp. 13-15" "pp. 17-18"
      "retain the bounded numerical accuracy"
  | .derivePlateResult => sourcePair "pp. 6-15" "pp. 6-18"
      "assemble profile and drag" .reconstructedStep
  | .supplySteadyCalculation => sourcePair "pp. 15-21" "pp. 19-28"
      "calculate steady separation from a truncated expansion"
      .reconstructedStep
  | .retainSteadyScope => sourcePair "pp. 17, 20-21" "pp. 21, 27-28"
      "retain truncation and angle uncertainty"
  | .deriveSteadyResult => sourcePair "pp. 15-21" "pp. 19-28"
      "assemble qualified steady separation" .reconstructedStep
  | .supplyImpulsiveCalculation => sourcePair "pp. 22-27" "pp. 28-36"
      "calculate diffusion, convection, and impulsive onset"
      .reconstructedStep
  | .retainImpulsiveScope => sourcePair "p. 22" "p. 28"
      "restrict the result to separation onset"
  | .deriveImpulsiveResult => sourcePair "pp. 22-27" "pp. 28-36"
      "assemble impulsive onset and its validity scope" .reconstructedStep
  | .supplyAcceleratedCalculation => sourcePair "pp. 28-34" "pp. 36-49"
      "calculate the accelerated correction and separation zero"
      .reconstructedStep
  | .assessAcceleratedApproximation => sourcePair "p. 34" "p. 49"
      "appraise the lower-order error at about ten percent"
  | .retainSeriesConvergenceScope => sourcePair "pp. 28-34" "pp. 36-49"
      "retain the absent all-series convergence proof"
  | .assembleAcceleratedScope => sourcePair "p. 34" "p. 49"
      "combine controlled error and open convergence scope"
      .reconstructedStep
  | .deriveAcceleratedResult => sourcePair "pp. 28-34" "pp. 36-49"
      "assemble corrected accelerated onset" .reconstructedStep
  | .supplyCylinderCalculation => sourcePair "pp. 35-37" "pp. 49-57"
      "calculate circular-cylinder applications" .reconstructedStep
  | .retainCylinderScope => sourcePair "pp. 35-37" "pp. 50-57"
      "retain parameter and quantitative-figure limits"
  | .deriveCylinderResult => sourcePair "pp. 35-37" "pp. 49-57"
      "assemble qualified cylinder applications" .reconstructedStep
  | .assembleCompleteResult => sourcePair "pp. 1-37" "pp. 1-57"
      "assemble all calculation routes" .reconstructedStep
  | .retainEpistemicScope => sourcePair
      "pp. 6, 13-15, 17, 21-22, 34-37"
      "pp. 5, 17-18, 21, 28, 49-57"
      "retain the paper's qualifications and open obligations"
  | .deriveQualifiedResult => sourcePair "pp. 1-37" "pp. 1-57"
      "derive the complete qualified assessment" .reconstructedStep

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def programRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .smallFrictionProgram, kind := .importedSmallFrictionProgram,
    dependsOn := [],
    steps := [.stateProblem, .supplyInheritedCalculation,
      .deriveProgramResult], outputs := [.programResult] }

def reductionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thinLayerReduction, kind := .thinLayerEquationReduction,
    dependsOn := [.smallFrictionProgram],
    steps := [.supplyReductionCalculation, .deriveReductionResult],
    outputs := [.reductionResult] }

def mechanismRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .separationMechanism, kind := .qualitativeSeparationExplanation,
    dependsOn := [.thinLayerReduction],
    steps := [.supplyMechanismCalculation, .retainMechanismScope,
      .deriveMechanismResult], outputs := [.mechanismResult] }

def similarityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .flatPlateSimilarity, kind := .mechanicalSimilarityReduction,
    dependsOn := [.thinLayerReduction],
    steps := [.statePlateSetup, .supplySimilarityCalculation,
      .deriveSimilarityResult, .deriveSimilarityFormula],
    outputs := [.similarityResult, .similarityFormula] }

def flatPlateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .flatPlateDrag, kind := .matchedProfileAndDrag,
    dependsOn := [.flatPlateSimilarity],
    steps := [.supplyMatchingCalculation, .supplyDragCalculation,
      .deriveDragFormula, .retainPlateScope, .derivePlateResult],
    outputs := [.dragFormula, .plateResult] }

def steadyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .steadySeparation, kind := .truncatedSteadySeparation,
    dependsOn := [.separationMechanism],
    steps := [.supplySteadyCalculation, .retainSteadyScope,
      .deriveSteadyResult], outputs := [.steadyResult] }

def impulsiveRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .impulsiveStart, kind := .impulsiveOnsetExpansion,
    dependsOn := [.thinLayerReduction],
    steps := [.supplyImpulsiveCalculation, .retainImpulsiveScope,
      .deriveImpulsiveResult], outputs := [.impulsiveResult] }

def acceleratedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .acceleratedStart, kind := .correctedAcceleratedOnset,
    dependsOn := [.impulsiveStart],
    steps := [.supplyAcceleratedCalculation,
      .assessAcceleratedApproximation, .retainSeriesConvergenceScope,
      .assembleAcceleratedScope, .deriveAcceleratedResult],
    outputs := [.acceleratedResult] }

def cylinderRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cylinderApplications, kind := .circularCylinderApplications,
    dependsOn := [.steadySeparation, .impulsiveStart, .acceleratedStart],
    steps := [.supplyCylinderCalculation, .retainCylinderScope,
      .deriveCylinderResult], outputs := [.cylinderResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completeScopedAssessment,
    dependsOn := [.smallFrictionProgram, .thinLayerReduction,
      .separationMechanism, .flatPlateSimilarity, .flatPlateDrag,
      .steadySeparation, .impulsiveStart, .acceleratedStart,
      .cylinderApplications],
    steps := [.assembleCompleteResult, .retainEpistemicScope,
      .deriveQualifiedResult], outputs := [.qualifiedResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [programRoute, reductionRoute, mechanismRoute, similarityRoute,
    flatPlateRoute, steadyRoute, impulsiveRoute, acceleratedRoute,
    cylinderRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Blasius thin-boundary-layer calculations (1907/1908)"
    sources := sourcePair "pp. 1-37" "pp. 1-57"
      "complete original paper and official translation"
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

theorem routes_have_exact_predecessor_graph :
    programRoute.dependsOn = [] ∧
      reductionRoute.dependsOn = [.smallFrictionProgram] ∧
      mechanismRoute.dependsOn = [.thinLayerReduction] ∧
      similarityRoute.dependsOn = [.thinLayerReduction] ∧
      flatPlateRoute.dependsOn = [.flatPlateSimilarity] ∧
      steadyRoute.dependsOn = [.separationMechanism] ∧
      impulsiveRoute.dependsOn = [.thinLayerReduction] ∧
      acceleratedRoute.dependsOn = [.impulsiveStart] ∧
      cylinderRoute.dependsOn =
        [.steadySeparation, .impulsiveStart, .acceleratedStart] ∧
      completeRoute.dependsOn =
        [.smallFrictionProgram, .thinLayerReduction,
          .separationMechanism, .flatPlateSimilarity, .flatPlateDrag,
          .steadySeparation, .impulsiveStart, .acceleratedStart,
          .cylinderApplications] := by
  native_decide

-- The calculation propositions are implication-shaped paper contracts.
-- Predecessor outputs are consumed when result steps apply those contracts.
theorem program_reduction_and_flat_plate_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyInheritedCalculation =
        some ([], .inheritedCalculation) ∧
      argument.stepRule? .supplyReductionCalculation =
        some ([], .reductionCalculation) ∧
      argument.stepRule? .supplyMechanismCalculation =
        some ([], .mechanismCalculation) ∧
      argument.stepRule? .supplySimilarityCalculation =
        some ([], .similarityCalculation) ∧
      argument.stepRule? .supplyMatchingCalculation =
        some ([], .matchingCalculation) ∧
      argument.stepRule? .supplyDragCalculation =
        some ([], .dragCalculation) := by
  decide

theorem separation_start_and_cylinder_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySteadyCalculation =
        some ([], .steadyCalculation) ∧
      argument.stepRule? .supplyImpulsiveCalculation =
        some ([], .impulsiveCalculation) ∧
      argument.stepRule? .supplyAcceleratedCalculation =
        some ([], .acceleratedCalculation) ∧
      argument.stepRule? .supplyCylinderCalculation =
        some ([], .cylinderCalculation) := by
  decide

theorem local_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .retainMechanismScope =
        some ([], .mechanismScope) ∧
      argument.stepRule? .retainPlateScope =
        some ([], .plateScope) ∧
      argument.stepRule? .retainSteadyScope =
        some ([], .steadyScope) ∧
      argument.stepRule? .retainImpulsiveScope =
        some ([], .impulsiveScope) := by
  decide

theorem accelerated_cylinder_and_epistemic_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .assessAcceleratedApproximation =
        some ([], .accelerationAssessment) ∧
      argument.stepRule? .retainSeriesConvergenceScope =
        some ([], .convergenceScope) ∧
      argument.stepRule? .retainCylinderScope =
        some ([], .cylinderScope) ∧
      argument.stepRule? .retainEpistemicScope =
        some ([], .epistemicScope) := by
  decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .statePlateSetup =
      some ([], .plateSetup) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .reductionResult .deriveProgramResult ∧
      argument.ClaimReliesOnStep
        .mechanismResult .deriveReductionResult ∧
      argument.ClaimReliesOnStep
        .similarityResult .deriveReductionResult ∧
      argument.ClaimReliesOnStep
        .similarityFormula .deriveSimilarityResult ∧
      argument.ClaimReliesOnStep
        .dragFormula .deriveSimilarityResult ∧
      argument.ClaimReliesOnStep
        .plateResult .deriveDragFormula ∧
      argument.ClaimReliesOnStep
        .steadyResult .deriveMechanismResult ∧
      argument.ClaimReliesOnStep
        .impulsiveResult .deriveReductionResult ∧
      argument.ClaimReliesOnStep
        .acceleratedResult .deriveImpulsiveResult ∧
      argument.ClaimReliesOnStep
        .cylinderResult .deriveSteadyResult ∧
      argument.ClaimReliesOnStep
        .cylinderResult .deriveImpulsiveResult ∧
      argument.ClaimReliesOnStep
        .cylinderResult .deriveAcceleratedResult ∧
      argument.ClaimReliesOnStep
        .qualifiedResult .assembleCompleteResult := by
  decide

theorem program_result_retains_physics_and_imported_reduction :
    argument.ClaimReliesOnJustification
        .programResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .programResult .importedResult := by
  decide

theorem flat_plate_result_retains_derivation_and_controlled_accuracy :
    argument.ClaimReliesOnJustification .plateResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
        .plateResult .controlledApproximation := by
  decide

theorem similarity_route_exposes_printed_boundary_value_problem :
    similarityRoute.outputs =
        [.similarityResult, .similarityFormula] ∧
      argument.stepRule? .deriveSimilarityFormula =
        some ([.similarityResult], .similarityFormula) ∧
      argument.ClaimReliesOnStep
        .similarityFormula .deriveSimilarityResult := by
  native_decide

theorem flat_plate_route_exposes_printed_drag_formula :
    flatPlateRoute.outputs = [.dragFormula, .plateResult] ∧
      argument.stepRule? .deriveDragFormula =
        some ([.similarityResult, .matchingCalculation, .dragCalculation],
          .dragFormula) ∧
      argument.ClaimReliesOnStep
        .dragFormula .deriveSimilarityResult ∧
      argument.ClaimReliesOnStep
        .plateResult .deriveDragFormula := by
  native_decide

theorem steady_result_retains_truncation_qualification :
    argument.ClaimReliesOnJustification .steadyResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
        .steadyResult .controlledApproximation := by
  decide

theorem accelerated_result_retains_calculation_accuracy_and_open_convergence :
    argument.ClaimReliesOnJustification
        .acceleratedResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
          .acceleratedResult .controlledApproximation ∧
        argument.ClaimReliesOnJustification
          .acceleratedResult .openObligation := by
  decide

theorem qualified_result_retains_imported_calculated_approximate_and_open_inputs :
    argument.ClaimReliesOnJustification .qualifiedResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .qualifiedResult .paperDerivation ∧
        argument.ClaimReliesOnJustification
            .qualifiedResult .controlledApproximation ∧
          argument.ClaimReliesOnJustification
            .qualifiedResult .openObligation := by
  decide

end PhysicsLogic.Papers.Blasius1908
