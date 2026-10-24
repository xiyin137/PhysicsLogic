import PhysicsLogic.Logic.Route

/-!
# Kolmogorov 1941 Local-Turbulence Source Map

Auxiliary provenance, paper order, and epistemic classification for
Kolmogorov's 1941 local-structure argument. Proposition-valued fluid physics
lives in `PhysicsLogic.Papers.KolmogorovLocalStructure1941`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KolmogorovLocalStructure1941

open PhysicsLogic.Logic

inductive Atom where
  | randomIncrementSetup
  | conditionalVersionScope
  | localHomogeneityDefinition
  | localIsotropyDefinition
  | localWholeFlowDistinction
  | localDefinitionsResult
  | highReInteriorSetup
  | localIsotropyApplicabilityHypothesis
  | selectedLawCorrespondence
  | cascadeHeuristicAssessment
  | localIsotropyApplicabilityResult
  | isotropicMomentSetup
  | isotropicMomentCalculation
  | isotropicMomentResult
  | incompressibleMomentSetup
  | incompressibilityMomentCalculation
  | localMomentResult
  | finitePointSimilaritySetup
  | firstSimilarityHypothesis
  | dimensionalNormalizationCalculation
  | firstSimilarityResult
  | inertialRangeSetup
  | inertialLimitPathSetup
  | secondSimilarityHypothesis
  | inertialScalingCalculation
  | inertialRangeResult
  | viscousRangeSetup
  | longitudinalTransverseCalculation
  | longitudinalTransverseResult
  | experimentalTestability
  | exactGlobalNonclaim
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | randomSetup
  | conditionalVersions
  | homogeneityDefinition
  | isotropyDefinition
  | localDistinction
  | definitionsResult
  | highReSetup
  | localHypothesis
  | lawCorrespondence
  | cascadeHeuristic
  | applicabilityResult
  | isotropicSetup
  | isotropicCalculation
  | isotropicResult
  | momentSetup
  | incompressibilityCalculation
  | momentResult
  | similarityEnsembles
  | firstHypothesis
  | normalizationCalculation
  | firstResult
  | inertialSetup
  | inertialLimitPath
  | secondHypothesis
  | inertialCalculation
  | inertialResult
  | viscousSetup
  | ratioCalculation
  | ratioResult
  | testability
  | nonGlobalScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateRandomSetup
  | qualifyConditionalVersions
  | defineLocalHomogeneity
  | defineLocalIsotropy
  | distinguishWholeFlowIsotropy
  | deriveDefinitionsResult
  | stateHighReInteriorSetup
  | advanceLocalIsotropyHypothesis
  | stateSelectedLawCorrespondence
  | retainCascadeHeuristic
  | deriveApplicabilityResult
  | extractIsotropicMomentSetup
  | supplyIsotropicMomentCalculation
  | deriveIsotropicMomentResult
  | stateIncompressibleMomentSetup
  | supplyIncompressibilityMomentCalculation
  | deriveMomentResult
  | selectSimilarityEnsembles
  | advanceFirstSimilarityHypothesis
  | supplyDimensionalNormalization
  | deriveFirstSimilarityResult
  | stateInertialRangeSetup
  | selectPhysicalInertialLimitPath
  | advanceSecondSimilarityHypothesis
  | supplyInertialScalingCalculation
  | deriveInertialRangeResult
  | stateViscousRangeSetup
  | supplyLongitudinalTransverseCalculation
  | deriveLongitudinalTransverseResult
  | retainExperimentalTestability
  | retainNonGlobalScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | localDefinitions
  | localIsotropyApplicability
  | localMomentStructure
  | firstSimilarityScaling
  | inertialRangeScaling
  | longitudinalTransverseRelations
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | incrementLawDefinitions
  | highReLocalIsotropyHypothesis
  | isotropicIncompressibleMoments
  | viscosityDissipationSimilarity
  | viscosityIndependentInertialScaling
  | rangeDependentMomentRelations
  | completeScopedAssessment
deriving DecidableEq, Repr

def russianText
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. N. Kolmogorov, Local structure of turbulence in an incompressible viscous fluid for very large Reynolds numbers, exact Russian reprint of Dokl. Akad. Nauk SSSR 30 (4) (1941), UFN 93 (1967)"
    locator := "Russian reprint " ++ pages ++ ": " ++ description
    relation := relation }

def englishText
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. N. Kolmogorov, Local structure of turbulence in an incompressible viscous fluid at very high Reynolds numbers, authorized translation by D. ter Haar, Soviet Physics Uspekhi 10 (1968)"
    locator := "English translation " ++ pages ++ ": " ++ description
    relation := relation }

def sourcePair
    (russianPages englishPages description : String)
    (relation : SourceRelation := .directStatement) : List SourceRef :=
  [russianText russianPages description relation,
    englishText englishPages description relation]

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .randomSetup .randomIncrementSetup .setupPremise
      (sourcePair "pp. 476-477, sec. 1, eqs. (1)-(2)"
        "p. 734, sec. 1, eqs. (1)-(2)"
        "treat velocity components as random variables, impose local bounded-moment conditions, choose a base event, and define relative coordinates, increments, and finite-point conditional laws"),
    paperClaim .conditionalVersions .conditionalVersionScope .intermediate
      (sourcePair "p. 477, sec. 1, conditional Fn before Definition 1"
        "p. 734, sec. 1, conditional Fn before Definition 1"
        "explicit modern qualification: joint-law reconstruction fixes conditional versions almost everywhere, at positive atoms, or at supported velocities for two weakly continuous versions; positive finite velocity cells have version-independent laws. The source supplies no version-selection regularity or finite-cell approximation bound"
        .reconstructedStep),
    paperClaim .homogeneityDefinition .localHomogeneityDefinition
      .termDefinition
      (sourcePair "p. 477, Definition 1"
        "p. 734, Definition 1"
        "define local homogeneity by independence of increment laws from base position, time, and base velocity while sampled points remain in the region"),
    paperClaim .isotropyDefinition .localIsotropyDefinition .termDefinition
      (sourcePair "p. 477, Definition 2"
        "p. 734, Definition 2"
        "define local isotropy as local homogeneity plus invariance under rotations and mirror reflections of the spatial axes"),
    paperClaim .localDistinction .localWholeFlowDistinction .intermediate
      (sourcePair "pp. 477-478, end sec. 1 and sec. 2"
        "p. 734, end sec. 1 and sec. 2"
        "distinguish local increment-law isotropy from Taylor isotropy of the whole turbulent velocity field: local laws additionally require time stationarity but constrain increments rather than absolute velocities, so no blanket ordering is asserted"
        .normalizedStatement),
    paperClaim .definitionsResult .localDefinitionsResult .mainConclusion
      (sourcePair "pp. 476-478, secs. 1-2"
        "p. 734, secs. 1-2"
        "assemble the random-increment setup, the derived conditional-version scope, and the two pointwise local definitions without asserting whole-flow isotropy"
        .reconstructedStep),

    paperClaim .highReSetup .highReInteriorSetup .setupPremise
      (sourcePair "pp. 477-478, sec. 2 and notes"
        "p. 734, sec. 2 and notes"
        "restrict the proposal using computed R=LU/nu, actual local-region extents, and positive boundary/regularity buffers; numerical cutoffs are explicit formalization choices, and printed T=U/L remains distinct from a stated L/U crossing-time correction"
        .reconstructedStep),
    paperClaim .localHypothesis .localIsotropyApplicabilityHypothesis
      .setupPremise
      (sourcePair "pp. 477-478, sec. 2"
        "p. 734, sec. 2"
        "advance a retained locally isotropic increment description in that restricted regime as plausible; do not assert exact conditional independence for the actual finite-variance velocity field"),
    paperClaim .lawCorrespondence .selectedLawCorrespondence .setupPremise
      (sourcePair "pp. 477-478, sec. 2, good-approximation qualification"
        "p. 734, sec. 2, good-approximation qualification"
        "additional formalization input: bound selected actual-versus-retained finite-point probability errors; the source specifies neither this error metric nor a numerical tolerance"
        .reconstructedStep),
    paperClaim .cascadeHeuristic .cascadeHeuristicAssessment .intermediate
      (sourcePair "pp. 477-478, sec. 2 note"
        "p. 734, sec. 2 note"
        "motivate local isotropy by nested ripples transferring energy to smaller scales until viscosity dissipates the smallest ripples, without presenting a rigorous cascade proof"
        .normalizedStatement),
    paperClaim .applicabilityResult .localIsotropyApplicabilityResult
      .mainConclusion
      (sourcePair "pp. 477-478, sec. 2"
        "p. 734, sec. 2"
        "obtain a conditional, approximate, tentative local-isotropy result in the selected high-Reynolds interior regime"
        .reconstructedStep),

    paperClaim .isotropicSetup .isotropicMomentSetup .setupPremise
      (sourcePair "p. 478, sec. 3, before eq. (3)"
        "p. 735, sec. 3, before eq. (3)"
        "use local isotropy as the sole physical setup for equations (3)-(11), before invoking incompressibility"
        .normalizedStatement),
    paperClaim .isotropicCalculation .isotropicMomentCalculation .intermediate
      (sourcePair "pp. 478-479, sec. 3, eqs. (3)-(11)"
        "p. 735, sec. 3, eqs. (3)-(11)"
        "derive zero first moments and the isotropic second-moment tensor form before using incompressibility"
        .reconstructedStep),
    paperClaim .isotropicResult .isotropicMomentResult .mainConclusion
      (sourcePair "pp. 478-479, sec. 3, eqs. (3)-(11)"
        "p. 735, sec. 3, eqs. (3)-(11)"
        "retain the isotropy-only longitudinal and transverse moment structure"
        .normalizedStatement),
    paperClaim .momentSetup .incompressibleMomentSetup .setupPremise
      (sourcePair "p. 479, sec. 3, before eq. (12)"
        "p. 735, sec. 3, before eq. (12)"
        "then invoke incompressibility for the additional relations"),
    paperClaim .incompressibilityCalculation
      .incompressibilityMomentCalculation .intermediate
      (sourcePair "p. 479, sec. 3, eqs. (12)-(14)"
        "p. 735, sec. 3, eqs. (12)-(14)"
        "derive the longitudinal-transverse differential relation and calculate mean dissipation from velocity gradients; equation (12) retains r B_dd'(r) = 2(B_nn(r)-B_dd(r)) on its positive local separation domain"
        .reconstructedStep),
    paperClaim .momentResult .localMomentResult .mainConclusion
      (sourcePair "pp. 478-479, sec. 3, eqs. (3)-(14)"
        "p. 735, sec. 3, eqs. (3)-(14)"
        "join the isotropy-only moment structure to the separate incompressibility relation and dissipation calculation, retaining the printed equation-(12) radial differential identity"
        .normalizedStatement),

    paperClaim .similarityEnsembles .finitePointSimilaritySetup .setupPremise
      (sourcePair "pp. 476-477, sec. 1; pp. 479-480, sec. 4, eqs. (15)-(19)"
        "pp. 734-735, secs. 1 and 4, eqs. (15)-(19)"
        "additional formalization choice: realize the nonempty in-scope class by regular incompressible local increment ensembles, match selected field and law readouts, and select a representative on each supported normalized configuration; the universal profile is its actual second moment, and independence of the representative is derived rather than assumed"
        .reconstructedStep),
    paperClaim .firstHypothesis .firstSimilarityHypothesis .setupPremise
      (sourcePair "pp. 479-480, sec. 4"
        "p. 735, sec. 4"
        "state that equal viscosity and actual strain dissipation determine every admissible finite-point increment law at common relative coordinates, including after positive changes of length and time units; normalized agreement is derived separately"),
    paperClaim .normalizationCalculation .dimensionalNormalizationCalculation
      .intermediate
      (sourcePair "pp. 479-480, sec. 4, eqs. (15)-(20)"
        "p. 735, sec. 4, eqs. (15)-(20)"
        "rescale coordinates, velocity, viscosity, and dissipation; retain lambda = nu^(3/4)/epsilon^(1/4), sigma = sqrt(nu/epsilon), the induced velocity scale, and B_dd(r) = sqrt(nu epsilon) beta_dd(r/lambda) only on admissible local separations and in-scope family members; select the dissipation-based unit normalization from (16), keeping the ambiguous juxtaposition in printed (18) and its possible readings separate"
        .reconstructedStep),
    paperClaim .firstResult .firstSimilarityResult .mainConclusion
      (sourcePair "pp. 479-480, sec. 4, eqs. (15)-(20)"
        "p. 735, sec. 4, eqs. (15)-(20)"
        "derive agreement of all admissible normalized joint laws from common unit viscosity and dissipation, then identify the universal moment profile with every representing flow throughout the union of supported local configurations"
        .normalizedStatement),

    paperClaim .inertialSetup .inertialRangeSetup .setupPremise
      (sourcePair "pp. 480-481, sec. 5"
        "pp. 735-736, sec. 5"
        "take separations large compared with the viscous scale while retaining the inherited local-region restriction"),
    paperClaim .inertialLimitPath .inertialLimitPathSetup .setupPremise
      (sourcePair "pp. 477-478, sec. 2; pp. 480-481, sec. 5, eqs. (22)-(24)"
        "p. 734, sec. 2; pp. 735-736, sec. 5, eqs. (22)-(24)"
        "additional formalization choice: select an admissible family with R tending to infinity, r/lambda tending to infinity, and r/L tending to zero; match every family member to its actual similarity ensemble and the selected flow to its zeroth member, rather than sending r to infinity at fixed L"
        .reconstructedStep),
    paperClaim .secondHypothesis .secondSimilarityHypothesis .setupPremise
      (sourcePair "p. 480, sec. 5"
        "p. 735, sec. 5"
        "state dissipation-only determination of the retained joint laws when every spatial offset and every distinct pairwise spatial difference is large compared with the viscous length and all events remain local; viscosity independence and full equation-(21) rescaling are derived consequences"),
    paperClaim .inertialCalculation .inertialScalingCalculation .intermediate
      (sourcePair "pp. 480-481, sec. 5, eqs. (21)-(23)"
        "pp. 735-736, sec. 5, eqs. (21)-(23)"
        "supply the dimensionless beta_dd(r') ~ C(r')^(2/3) calculation with a positive but numerically unspecified leading constant; the physical B_dd(r) ~ C epsilon^(2/3) r^(2/3) limit is separately checked from normalization along the selected admissible family"
        .reconstructedStep),
    paperClaim .inertialResult .inertialRangeResult .mainConclusion
      (sourcePair "pp. 480-481, sec. 5, eqs. (21)-(23)"
        "pp. 735-736, sec. 5, eqs. (21)-(23)"
        "obtain the value-level viscosity-independent two-thirds asymptotics only in the intermediate separation regime"
        .normalizedStatement),

    paperClaim .viscousSetup .viscousRangeSetup .setupPremise
      (sourcePair "p. 481, after eq. (24)"
        "p. 736, after eq. (24)"
        "select separations small compared with the viscous scale for the distinct dissipative-range relation"),
    paperClaim .ratioCalculation .longitudinalTransverseCalculation
      .intermediate
      (sourcePair "p. 481, eqs. (24)-(25)"
        "p. 736, eqs. (24)-(25)"
        "combine the actual radial incompressibility identity with a separately exposed differentiated-asymptotic calculation to derive B_nn/B_dd tending to 4/3 along the same inertial family; retain the distinct small-positive-separation limit 2 as a viscous calculation, without silently differentiating a value asymptotic"
        .reconstructedStep),
    paperClaim .ratioResult .longitudinalTransverseResult .mainConclusion
      (sourcePair "p. 481, eqs. (24)-(25)"
        "p. 736, eqs. (24)-(25)"
        "retain distinct value-level longitudinal-transverse asymptotics on the two sides of the viscous scale"
        .normalizedStatement),

    paperClaim .testability .experimentalTestability .intermediate
      (sourcePair "p. 478, end sec. 2"
        "p. 734, end sec. 2"
        "offer calculated consequences so the hypothesis can be tested in specific experiments"
        .normalizedStatement),
    paperClaim .nonGlobalScope .exactGlobalNonclaim .intermediate
      (sourcePair "pp. 477-478, secs. 1-2"
        "p. 734, secs. 1-2"
        "withhold exact global validity by contrasting rough whole-flow isotropy with approximate local interior applicability"
        .normalizedStatement),
    paperClaim .completeResult .completePaperResult .mainConclusion
      (sourcePair "pp. 476-481, secs. 1-5"
        "pp. 734-736, secs. 1-5"
        "assemble definitions, expected similarity hypotheses, paper calculations, range qualifications, and experimental testability without promoting the hypotheses to established laws"
        .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateRandomSetup, premises := [], conclusion := .randomSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .qualifyConditionalVersions, premises := [.randomSetup],
      conclusion := .conditionalVersions, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .defineLocalHomogeneity, premises := [],
      conclusion := .homogeneityDefinition, inference := .introduce,
      justification := .definition },
    { id := .defineLocalIsotropy, premises := [],
      conclusion := .isotropyDefinition, inference := .introduce,
      justification := .definition },
    { id := .distinguishWholeFlowIsotropy, premises := [],
      conclusion := .localDistinction, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveDefinitionsResult,
      premises := [.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
        .localDistinction], conclusion := .definitionsResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateHighReInteriorSetup, premises := [],
      conclusion := .highReSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .advanceLocalIsotropyHypothesis, premises := [],
      conclusion := .localHypothesis, inference := .approximation,
      justification := .authorExpectation },
    { id := .stateSelectedLawCorrespondence, premises := [],
      conclusion := .lawCorrespondence, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainCascadeHeuristic, premises := [],
      conclusion := .cascadeHeuristic, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveApplicabilityResult,
      premises := [.definitionsResult, .highReSetup, .localHypothesis,
        .lawCorrespondence, .cascadeHeuristic], conclusion := .applicabilityResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .extractIsotropicMomentSetup,
      premises := [.applicabilityResult], conclusion := .isotropicSetup,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .supplyIsotropicMomentCalculation, premises := [],
      conclusion := .isotropicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIsotropicMomentResult,
      premises := [.isotropicSetup, .isotropicCalculation],
      conclusion := .isotropicResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .stateIncompressibleMomentSetup,
      premises := [], conclusion := .momentSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyIncompressibilityMomentCalculation, premises := [],
      conclusion := .incompressibilityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMomentResult,
      premises := [.isotropicResult, .momentSetup,
        .incompressibilityCalculation],
      conclusion := .momentResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .selectSimilarityEnsembles, premises := [],
      conclusion := .similarityEnsembles,
      inference := .introduce, justification := .interpretiveInference },
    { id := .advanceFirstSimilarityHypothesis, premises := [],
      conclusion := .firstHypothesis,
      inference := .introduce, justification := .authorExpectation },
    { id := .supplyDimensionalNormalization, premises := [],
      conclusion := .normalizationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFirstSimilarityResult,
      premises := [.momentResult, .similarityEnsembles, .firstHypothesis,
        .normalizationCalculation], conclusion := .firstResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateInertialRangeSetup, premises := [],
      conclusion := .inertialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .selectPhysicalInertialLimitPath, premises := [],
      conclusion := .inertialLimitPath, inference := .introduce,
      justification := .interpretiveInference },
    { id := .advanceSecondSimilarityHypothesis, premises := [],
      conclusion := .secondHypothesis, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyInertialScalingCalculation, premises := [],
      conclusion := .inertialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveInertialRangeResult,
      premises := [.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
        .inertialCalculation], conclusion := .inertialResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateViscousRangeSetup, premises := [],
      conclusion := .viscousSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyLongitudinalTransverseCalculation, premises := [],
      conclusion := .ratioCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLongitudinalTransverseResult,
      premises := [.momentResult, .inertialResult, .viscousSetup,
        .ratioCalculation], conclusion := .ratioResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .retainExperimentalTestability, premises := [],
      conclusion := .testability, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainNonGlobalScope, premises := [],
      conclusion := .nonGlobalScope, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .assembleCompleteResult,
      premises := [.definitionsResult, .applicabilityResult, .momentResult,
        .firstResult, .inertialResult, .ratioResult, .testability,
        .nonGlobalScope], conclusion := .completeResult,
      inference := .logicalComposition, justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateRandomSetup =>
      sourcePair "pp. 476-477, sec. 1" "p. 734, sec. 1"
        "introduce the random velocity field and relative increment laws"
  | .qualifyConditionalVersions =>
      sourcePair "p. 477, sec. 1, conditional Fn and Definition 1"
        "p. 734, sec. 1, conditional Fn and Definition 1"
        "derive the version scope from actual joint-measure reconstruction; preserve the pointwise source definition and expose atomic, supported weak-continuity, and finite-cell access as qualifications, not source assertions"
        .reconstructedStep
  | .defineLocalHomogeneity =>
      sourcePair "p. 477, Definition 1" "p. 734, Definition 1"
        "define local homogeneity"
  | .defineLocalIsotropy =>
      sourcePair "p. 477, Definition 2" "p. 734, Definition 2"
        "define local isotropy"
  | .distinguishWholeFlowIsotropy =>
      sourcePair "pp. 477-478" "p. 734"
        "contrast local isotropy with Taylor whole-flow isotropy"
  | .deriveDefinitionsResult =>
      sourcePair "pp. 476-478, secs. 1-2" "p. 734, secs. 1-2"
        "assemble the definition route" .reconstructedStep
  | .stateHighReInteriorSetup =>
      sourcePair "pp. 477-478, sec. 2" "p. 734, sec. 2"
        "state high-Reynolds interior-region qualifications"
  | .advanceLocalIsotropyHypothesis =>
      sourcePair "pp. 477-478, sec. 2" "p. 734, sec. 2"
        "advance approximate local isotropy as plausible and unproved"
  | .stateSelectedLawCorrespondence =>
      sourcePair "pp. 477-478, sec. 2" "p. 734, sec. 2"
        "state the selected probability-error correspondence as an additional explicit accuracy input, not a bound computed by the author"
        .reconstructedStep
  | .retainCascadeHeuristic =>
      sourcePair "pp. 477-478, sec. 2 note" "p. 734, sec. 2 note"
        "retain the nested-ripple motivation as heuristic"
  | .deriveApplicabilityResult =>
      sourcePair "pp. 477-478, sec. 2" "p. 734, sec. 2"
        "derive the conditional local-applicability result"
        .reconstructedStep
  | .extractIsotropicMomentSetup =>
      sourcePair "p. 478, sec. 3, before eq. (3)"
        "p. 735, sec. 3, before eq. (3)"
        "retain only local isotropy for the first moment calculation"
        .reconstructedStep
  | .supplyIsotropicMomentCalculation =>
      sourcePair "pp. 478-479, eqs. (3)-(11)"
        "p. 735, eqs. (3)-(11)"
        "calculate the isotropy-only moment relations"
        .reconstructedStep
  | .deriveIsotropicMomentResult =>
      sourcePair "pp. 478-479, eqs. (3)-(11)"
        "p. 735, eqs. (3)-(11)"
        "assemble the isotropy-only moment result" .reconstructedStep
  | .stateIncompressibleMomentSetup =>
      sourcePair "p. 479, before eq. (12)"
        "p. 735, before eq. (12)"
        "then invoke incompressibility"
  | .supplyIncompressibilityMomentCalculation =>
      sourcePair "p. 479, eqs. (12)-(14)"
        "p. 735, eqs. (12)-(14)"
        "calculate the incompressibility relation and mean dissipation"
        .reconstructedStep
  | .deriveMomentResult =>
      sourcePair "pp. 478-479, sec. 3" "p. 735, sec. 3"
        "join isotropy-only and incompressibility-dependent results"
        .reconstructedStep
  | .selectSimilarityEnsembles =>
      sourcePair "pp. 476-477 and 479-480, local laws and normalized units"
        "pp. 734-735, local laws and normalized units"
        "explicit interpretation: realize the scoped ensemble class and select normalized-law representatives on supported configurations without assuming cross-flow agreement or a global reference-flow domain"
        .reconstructedStep
  | .advanceFirstSimilarityHypothesis =>
      sourcePair "pp. 479-480, sec. 4" "p. 735, sec. 4"
        "state the first similarity hypothesis"
  | .supplyDimensionalNormalization =>
      sourcePair "pp. 479-480, eqs. (15)-(20)"
        "p. 735, eqs. (15)-(20)"
        "calculate the explicit viscous powers and universal normalized form"
        .reconstructedStep
  | .deriveFirstSimilarityResult =>
      sourcePair "pp. 479-480, sec. 4" "p. 735, sec. 4"
        "derive the first-similarity result" .reconstructedStep
  | .stateInertialRangeSetup =>
      sourcePair "pp. 480-481, sec. 5" "pp. 735-736, sec. 5"
        "select intermediate separations"
  | .selectPhysicalInertialLimitPath =>
      sourcePair "pp. 477-478 and 480-481, local scope and eqs. (22)-(24)"
        "pp. 734-736, local scope and eqs. (22)-(24)"
        "explicit formalization choice: interpret the physical asymptotics along an admissible family retaining both scale separations, with actual moments and strain dissipation"
        .reconstructedStep
  | .advanceSecondSimilarityHypothesis =>
      sourcePair "p. 480, sec. 5" "p. 735, sec. 5"
        "state viscosity-independent second similarity"
  | .supplyInertialScalingCalculation =>
      sourcePair "pp. 480-481, eqs. (21)-(23)"
        "pp. 735-736, eqs. (21)-(23)"
        "supply the positive dimensionless leading asymptotic; derive its physical form by the checked normalization and limit-composition theorem"
        .reconstructedStep
  | .deriveInertialRangeResult =>
      sourcePair "pp. 480-481, sec. 5" "pp. 735-736, sec. 5"
        "assemble the inertial-range result" .reconstructedStep
  | .stateViscousRangeSetup =>
      sourcePair "p. 481, after eq. (24)" "p. 736, after eq. (24)"
        "select the small-separation viscous range"
  | .supplyLongitudinalTransverseCalculation =>
      sourcePair "p. 481, eqs. (24)-(25)" "p. 736, eqs. (24)-(25)"
        "expose the actual radial identity and differentiated-asymptotic obligation for the inertial ratio, and the separate small-radius viscous calculation"
        .reconstructedStep
  | .deriveLongitudinalTransverseResult =>
      sourcePair "p. 481, eqs. (24)-(25)" "p. 736, eqs. (24)-(25)"
        "assemble the two range relations" .reconstructedStep
  | .retainExperimentalTestability =>
      sourcePair "p. 478, end sec. 2" "p. 734, end sec. 2"
        "interpret the consequences as experimentally testable"
  | .retainNonGlobalScope =>
      sourcePair "pp. 477-478, secs. 1-2" "p. 734, secs. 1-2"
        "retain approximate local rather than exact global scope"
  | .assembleCompleteResult =>
      sourcePair "pp. 476-481, secs. 1-5" "pp. 734-736, secs. 1-5"
        "assemble the complete scoped argument" .reconstructedStep

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def definitionsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localDefinitions,
    kind := .incrementLawDefinitions,
    dependsOn := [],
    steps := [.stateRandomSetup, .qualifyConditionalVersions, .defineLocalHomogeneity,
      .defineLocalIsotropy, .distinguishWholeFlowIsotropy,
      .deriveDefinitionsResult],
    outputs := [.definitionsResult] }

def applicabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localIsotropyApplicability,
    kind := .highReLocalIsotropyHypothesis,
    dependsOn := [.localDefinitions],
    steps := [.stateHighReInteriorSetup, .advanceLocalIsotropyHypothesis,
      .stateSelectedLawCorrespondence, .retainCascadeHeuristic,
      .deriveApplicabilityResult],
    outputs := [.applicabilityResult] }

def momentsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localMomentStructure,
    kind := .isotropicIncompressibleMoments,
    dependsOn := [.localIsotropyApplicability],
    steps := [.extractIsotropicMomentSetup,
      .supplyIsotropicMomentCalculation,
      .deriveIsotropicMomentResult, .stateIncompressibleMomentSetup,
      .supplyIncompressibilityMomentCalculation, .deriveMomentResult],
    outputs := [.momentResult] }

def firstSimilarityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .firstSimilarityScaling,
    kind := .viscosityDissipationSimilarity,
    dependsOn := [.localMomentStructure],
    steps := [.selectSimilarityEnsembles, .advanceFirstSimilarityHypothesis,
      .supplyDimensionalNormalization, .deriveFirstSimilarityResult],
    outputs := [.firstResult] }

def inertialRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .inertialRangeScaling,
    kind := .viscosityIndependentInertialScaling,
    dependsOn := [.firstSimilarityScaling],
    steps := [.stateInertialRangeSetup,
      .selectPhysicalInertialLimitPath,
      .advanceSecondSimilarityHypothesis,
      .supplyInertialScalingCalculation, .deriveInertialRangeResult],
    outputs := [.inertialResult] }

def ratioRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .longitudinalTransverseRelations,
    kind := .rangeDependentMomentRelations,
    dependsOn := [.localMomentStructure, .inertialRangeScaling],
    steps := [.stateViscousRangeSetup,
      .supplyLongitudinalTransverseCalculation,
      .deriveLongitudinalTransverseResult],
    outputs := [.ratioResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment,
    kind := .completeScopedAssessment,
    dependsOn := [.localDefinitions, .localIsotropyApplicability,
      .localMomentStructure, .firstSimilarityScaling,
      .inertialRangeScaling, .longitudinalTransverseRelations],
    steps := [.retainExperimentalTestability, .retainNonGlobalScope,
      .assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [definitionsRoute, applicabilityRoute, momentsRoute,
    firstSimilarityRoute, inertialRoute, ratioRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Kolmogorov local-isotropy and similarity argument (1941)"
    sources :=
      sourcePair "pp. 476-481" "pp. 734-736"
        "complete exact Russian reprint and authorized translation"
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
    definitionsRoute.dependsOn = [] ∧
      applicabilityRoute.dependsOn = [.localDefinitions] ∧
      momentsRoute.dependsOn = [.localIsotropyApplicability] ∧
      firstSimilarityRoute.dependsOn = [.localMomentStructure] ∧
      inertialRoute.dependsOn = [.firstSimilarityScaling] ∧
      ratioRoute.dependsOn =
        [.localMomentStructure, .inertialRangeScaling] ∧
      completeRoute.dependsOn =
        [.localDefinitions, .localIsotropyApplicability,
          .localMomentStructure, .firstSimilarityScaling,
          .inertialRangeScaling, .longitudinalTransverseRelations] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds definitionsRoute = [] ∧
      routedArgument.routeDependencyIds applicabilityRoute =
        [.localDefinitions] ∧
      routedArgument.routeDependencyIds momentsRoute =
        [.localIsotropyApplicability, .localDefinitions] ∧
      routedArgument.routeDependencyIds firstSimilarityRoute =
        [.localMomentStructure, .localIsotropyApplicability,
          .localDefinitions] ∧
      routedArgument.routeDependencyIds inertialRoute =
        [.firstSimilarityScaling, .localMomentStructure,
          .localIsotropyApplicability, .localDefinitions] ∧
      routedArgument.routeDependencyIds ratioRoute =
        [.localMomentStructure, .inertialRangeScaling,
          .localIsotropyApplicability, .firstSimilarityScaling,
          .localDefinitions] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.localDefinitions, .localIsotropyApplicability,
          .localMomentStructure, .firstSimilarityScaling,
          .inertialRangeScaling, .longitudinalTransverseRelations] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    definitionsRoute.outputs = [.definitionsResult] ∧
      applicabilityRoute.outputs = [.applicabilityResult] ∧
      momentsRoute.outputs = [.momentResult] ∧
      firstSimilarityRoute.outputs = [.firstResult] ∧
      inertialRoute.outputs = [.inertialResult] ∧
      ratioRoute.outputs = [.ratioResult] ∧
      completeRoute.outputs = [.completeResult] := by
  native_decide

-- Definitions, scope assumptions, hypotheses, calculations, heuristics, and
-- assessments are source inputs. Later result steps apply them; predecessor
-- claims do not manufacture implication-valued contracts.
theorem early_source_inputs_and_contracts_are_premise_free :
    argument.stepRule? .stateRandomSetup =
        some ([], .randomSetup) ∧
      argument.stepRule? .defineLocalHomogeneity =
        some ([], .homogeneityDefinition) ∧
      argument.stepRule? .defineLocalIsotropy =
        some ([], .isotropyDefinition) ∧
      argument.stepRule? .distinguishWholeFlowIsotropy =
        some ([], .localDistinction) ∧
      argument.stepRule? .stateHighReInteriorSetup =
        some ([], .highReSetup) ∧
      argument.stepRule? .advanceLocalIsotropyHypothesis =
        some ([], .localHypothesis) ∧
      argument.stepRule? .stateSelectedLawCorrespondence =
        some ([], .lawCorrespondence) ∧
      argument.stepRule? .retainCascadeHeuristic =
        some ([], .cascadeHeuristic) ∧
      argument.stepRule? .supplyIsotropicMomentCalculation =
        some ([], .isotropicCalculation) ∧
      argument.stepRule? .stateIncompressibleMomentSetup =
        some ([], .momentSetup) ∧
      argument.stepRule? .supplyIncompressibilityMomentCalculation =
        some ([], .incompressibilityCalculation) := by
  native_decide

theorem late_source_inputs_and_contracts_are_premise_free :
    argument.stepRule? .selectSimilarityEnsembles =
        some ([], .similarityEnsembles) ∧
      argument.stepRule? .advanceFirstSimilarityHypothesis =
        some ([], .firstHypothesis) ∧
      argument.stepRule? .supplyDimensionalNormalization =
        some ([], .normalizationCalculation) ∧
      argument.stepRule? .stateInertialRangeSetup =
        some ([], .inertialSetup) ∧
      argument.stepRule? .advanceSecondSimilarityHypothesis =
        some ([], .secondHypothesis) ∧
      argument.stepRule? .supplyInertialScalingCalculation =
        some ([], .inertialCalculation) ∧
      argument.stepRule? .stateViscousRangeSetup =
        some ([], .viscousSetup) ∧
      argument.stepRule? .supplyLongitudinalTransverseCalculation =
        some ([], .ratioCalculation) ∧
      argument.stepRule? .retainExperimentalTestability =
        some ([], .testability) ∧
      argument.stepRule? .retainNonGlobalScope =
        some ([], .nonGlobalScope) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .qualifyConditionalVersions =
        some ([.randomSetup], .conditionalVersions) ∧
      argument.stepRule? .deriveDefinitionsResult =
        some ([.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
          .localDistinction], .definitionsResult) ∧
      argument.stepRule? .deriveApplicabilityResult =
        some ([.definitionsResult, .highReSetup, .localHypothesis,
          .lawCorrespondence, .cascadeHeuristic], .applicabilityResult) ∧
      argument.stepRule? .extractIsotropicMomentSetup =
        some ([.applicabilityResult], .isotropicSetup) ∧
      argument.stepRule? .deriveIsotropicMomentResult =
        some ([.isotropicSetup, .isotropicCalculation],
          .isotropicResult) ∧
      argument.stepRule? .deriveMomentResult =
        some ([.isotropicResult, .momentSetup,
          .incompressibilityCalculation], .momentResult) ∧
      argument.stepRule? .deriveFirstSimilarityResult =
        some ([.momentResult, .similarityEnsembles, .firstHypothesis,
          .normalizationCalculation], .firstResult) ∧
      argument.stepRule? .deriveInertialRangeResult =
                  some ([.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
          .inertialCalculation], .inertialResult) ∧
      argument.stepRule? .deriveLongitudinalTransverseResult =
        some ([.momentResult, .inertialResult, .viscousSetup,
          .ratioCalculation], .ratioResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.definitionsResult, .applicabilityResult, .momentResult,
          .firstResult, .inertialResult, .ratioResult, .testability,
          .nonGlobalScope], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveApplicabilityResult =
        some ([.definitionsResult, .highReSetup, .localHypothesis,
          .lawCorrespondence, .cascadeHeuristic], .applicabilityResult) ∧
      argument.stepRule? .extractIsotropicMomentSetup =
        some ([.applicabilityResult], .isotropicSetup) ∧
      argument.stepRule? .deriveFirstSimilarityResult =
        some ([.momentResult, .similarityEnsembles, .firstHypothesis,
          .normalizationCalculation], .firstResult) ∧
      argument.stepRule? .deriveInertialRangeResult =
            some ([.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
          .inertialCalculation], .inertialResult) ∧
      argument.stepRule? .deriveLongitudinalTransverseResult =
        some ([.momentResult, .inertialResult, .viscousSetup,
          .ratioCalculation], .ratioResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.definitionsResult, .applicabilityResult, .momentResult,
          .firstResult, .inertialResult, .ratioResult, .testability,
          .nonGlobalScope], .completeResult) := by
  native_decide

theorem applicability_result_retains_expected_and_approximate_status :
    argument.ClaimReliesOnJustification
        .applicabilityResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .applicabilityResult .physicalPrinciple := by
  decide

theorem first_similarity_result_retains_hypothesis_and_paper_calculation :
    argument.ClaimReliesOnJustification
        .firstResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .firstResult .paperDerivation := by
  decide

theorem inertial_result_retains_hypothesis_and_dimensional_calculation :
    argument.ClaimReliesOnJustification
        .inertialResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .inertialResult .paperDerivation := by
  decide

theorem complete_result_retains_expected_deductive_and_interpretive_scope :
    argument.ClaimReliesOnJustification
        .completeResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
          .completeResult .paperDerivation ∧
        argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.KolmogorovLocalStructure1941
