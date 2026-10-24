import PhysicsLogic.Logic.Route

/-!
# Gubser-Klebanov-Polyakov 1998 Source Map

This auxiliary module records provenance and argument order in the original
arXiv v1 paper. Semantic content is defined in the primary paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GubserKlebanovPolyakov1998

open PhysicsLogic.Logic

inductive Atom where
  | d3NearHorizonSetup
  | boundarySourceSetup
  | generatingFunctionalProposal
  | sourceGeneratesConnectedCorrelators
  | functionalDifferentiationCalculation
  | sharedBoundaryDictionary
  | leadingLargeNSupergravityScope
  | controlledCorrelatorApproximation

  | asymptoticSymmetryCalculation
  | boundaryConformalSymmetry

  | minimalMasslessScalarSetup
  | masslessScalarFluxCalculation
  | masslessScalarFormula
  | quadraticMasslessActionScope
  | masslessTwoPointScaling

  | stressTensorSetup
  | gravitonMinimalScalarIdentification
  | stressTensorNormalizationCalculation
  | absorptionComparison
  | stressTensorCentralCharge

  | higherPartialWaveCalculation
  | protectedPartialWaveDimensions

  | massiveStringWaveCalculation
  | massiveStringSourceFormula
  | strongCouplingDimensionApproximation
  | selectedLevelModerate
  | selectedLevelAsymptoticAccurate
  | massiveStringDimensionPrediction

  | massiveStateScopeAssessment
  | futureProgramAssessment
  | massiveLegFactorObligation
  | arbitraryExcitationExcluded
  | higherPointCalculationDeferred
  | universalMasslessProtectionExpected
  | supercurrentMultipletExtensionExpected
deriving DecidableEq, Repr

inductive ClaimId where
  | d3Setup
  | sourceSetup
  | functionalProposal
  | sourceGeneration
  | differentiationCalculation
  | boundaryDictionary
  | largeNScope
  | controlledApproximation

  | asymptoticCalculation
  | conformalSymmetry

  | masslessSetup
  | masslessCalculation
  | masslessFormula
  | quadraticScope
  | masslessResult

  | stressSetup
  | gravitonIdentification
  | stressNormalization
  | absorptionAgreement
  | centralChargeResult

  | partialWaveCalculation
  | partialWaveResult

  | massiveCalculation
  | massiveFormula
  | dimensionApproximation
  | moderateLevel
  | accurateAsymptotic
  | massiveResult

  | massiveScope
  | futureScope
  | legFactorOpen
  | highExcitationExcluded
  | higherPointsDeferred
  | masslessProtectionExpectation
  | multipletExtensionExpectation
deriving DecidableEq, Repr

inductive StepId where
  | stateD3Setup
  | stateBoundarySourceSetup
  | proposeFunctionalEquality
  | stateSourceGeneratingRole
  | stateDifferentiationCalculation
  | deriveSharedBoundaryDictionary
  | stateLargeNScope
  | deriveControlledApproximation

  | stateAsymptoticCalculation
  | deriveBoundaryConformalSymmetry

  | stateMasslessSetup
  | stateMasslessFluxCalculation
  | deriveMasslessFluxFormula
  | stateQuadraticScope
  | deriveMasslessTwoPointScaling

  | stateStressSetup
  | identifyGravitonWithMinimalScalar
  | stateStressNormalization
  | importAbsorptionComparison
  | deriveCentralCharge

  | statePartialWaveCalculation
  | deriveProtectedPartialWaveDimensions

  | stateMassiveWaveCalculation
  | deriveMassiveStringSourceFormula
  | stateStrongCouplingApproximation
  | restrictToModerateLevel
  | stateAsymptoticAccuracy
  | deriveMassiveDimensionPrediction

  | stateMassiveScopeAssessment
  | stateFutureProgramAssessment
  | retainLegFactorObligation
  | excludeArbitraryExcitation
  | retainHigherPointDeferral
  | recordMasslessProtectionExpectation
  | recordMultipletExtensionExpectation
deriving DecidableEq, Repr

inductive RouteId where
  | boundaryDictionary
  | asymptoticSymmetry
  | masslessScalar
  | stressTensor
  | absorptionCheck
  | higherPartialWaves
  | massiveStrings
  | programScope
deriving DecidableEq, Repr

inductive RouteKind where
  | proposalAndControlledApproximation
  | symmetryDerivation
  | semiclassicalCalculation
  | stressTensorNormalization
  | importedComparison
  | spectrumCalculation
  | scopedPrediction
  | qualifiedOutlook
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "S. S. Gubser, I. R. Klebanov, and A. M. Polyakov, Gauge Theory Correlators from Non-Critical String Theory (1998)"
    locator :=
      "arXiv:hep-th/9802109v1, author TeX " ++ locator
    relation := relation }

def source
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("lines " ++ lines ++ ": " ++ description) relation

def atomClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (lines description : String)
    (relation : SourceRelation := .directStatement) :
    Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [source lines description relation] }

def claims : List (Claim ClaimId Atom) :=
  [
    atomClaim .d3Setup .d3NearHorizonSetup .setupPremise
      "452-482" "D3 geometry, AdS_5 x S^5 throat, radial cutoff, and dimensions",
    atomClaim .sourceSetup .boundarySourceSetup .setupPremise
      "484-503, 640-672"
      "boundary data at z=R, vanishing at the horizon, and regular action-minimizing bulk solution",
    atomClaim .functionalProposal .generatingFunctionalProposal .mainConclusion
      "427-439, 484-494, 659-672"
      "proposed identification W=K=S for the connected generating functional"
      .normalizedStatement,
    atomClaim .sourceGeneration .sourceGeneratesConnectedCorrelators
      .termDefinition "492-508, 704-717"
      "W generates connected Green functions and its quadratic variation gives the two-point function",
    atomClaim .differentiationCalculation
      .functionalDifferentiationCalculation .intermediate
      "520-525, 704-717"
      "source variations of the on-shell action are used to obtain correlators"
      .reconstructedStep,
    atomClaim .boundaryDictionary .sharedBoundaryDictionary .mainConclusion
      "484-525, 653-717"
      "boundary source, on-shell action, and source differentiation form the correlator prescription"
      .reconstructedStep,
    atomClaim .largeNScope .leadingLargeNSupergravityScope .setupPremise
      "505-519"
      "classical supergravity captures leading large-N strong-coupling behavior with 1/N and alpha-prime corrections suppressed",
    atomClaim .controlledApproximation .controlledCorrelatorApproximation
      .mainConclusion "505-519, 725-732"
      "classical bulk derivatives reproduce the selected strong-coupling correlator sector in the controlled regime"
      .reconstructedStep,

    atomClaim .asymptoticCalculation .asymptoticSymmetryCalculation
      .intermediate "535-585"
      "allowed AdS metric variations and preserving diffeomorphisms reduce to the boundary conformal Killing equation",
    atomClaim .conformalSymmetry .boundaryConformalSymmetry .mainConclusion
      "579-587"
      "permissible asymptotic diffeomorphisms recover precisely the boundary conformal group",

    atomClaim .masslessSetup .minimalMasslessScalarSetup .setupPremise
      "612-672"
      "minimally coupled massless s-wave scalar, regular solution, and worldvolume operator coupling",
    atomClaim .masslessCalculation .masslessScalarFluxCalculation
      .intermediate "674-732"
      "boundary flux gives k^4 log(k^2 R^2), position-space inverse eighth power, and dimension four",
    atomClaim .masslessFormula .masslessScalarFormula .intermediate
      "704-732"
      "equations (20)-(22) retain the boundary-flux value, momentum-space nonanalytic coefficient, and position-space proportionality law",
    atomClaim .quadraticScope .quadraticMasslessActionScope .setupPremise
      "704-710, 799-810"
      "the quadratic minimal action supplies only the two-point function; higher points require interaction vertices",
    atomClaim .masslessResult .masslessTwoPointScaling .mainConclusion
      "710-732, 822-828"
      "selected massless operators retain dimension four at strong coupling and have inverse-eighth-power two-point scaling",

    atomClaim .stressSetup .stressTensorSetup .setupPremise
      "734-768"
      "metric perturbation couples to the stress tensor and the polarized graviton is the selected bulk field",
    atomClaim .gravitonIdentification .gravitonMinimalScalarIdentification
      .intermediate "765-775"
      "quadratic polarized-graviton action has the minimal-scalar normalization",
    atomClaim .stressNormalization .stressTensorNormalizationCalculation
      .intermediate "734-779"
      "stress-tensor two-point normalization gives c=N^2/4",
    atomClaim .centralChargeResult .stressTensorCentralCharge .mainConclusion
      "769-779"
      "the graviton two-point function fixes the large-N central charge",
    atomClaim .absorptionAgreement .absorptionComparison .evidence
      "781-797"
      "boundary calculation agrees with the prior full-D3 absorption calculation",

    atomClaim .partialWaveCalculation .higherPartialWaveCalculation
      .intermediate "836-881"
      "higher partial-wave equation, flux, and leading nonanalytic term",
    atomClaim .partialWaveResult .protectedPartialWaveDimensions
      .mainConclusion "871-881"
      "the l-th partial-wave operator has dimension 4+l equal to its bare dimension",

    atomClaim .massiveCalculation .massiveStringWaveCalculation
      .intermediate "883-950"
      "massive throat wave equation, radial index, two-point nonanalyticity, and exact dimension 2+nu",
    atomClaim .massiveFormula .massiveStringSourceFormula .intermediate
      "883-951"
      "displayed full-geometry and throat equations, level-mass and radius relations, normalized Bessel profile, nonanalytic coefficient, exact 2+nu dimension, and 2nu momentum power are retained literally",
    atomClaim .dimensionApproximation .strongCouplingDimensionApproximation
      .intermediate "952-965"
      "large-'t Hooft-coupling leading dimension formula for moderately excited states",
    atomClaim .moderateLevel .selectedLevelModerate .setupPremise
      "960-965" "selected string level lies within the stated moderate-excitation scope",
    atomClaim .accurateAsymptotic .selectedLevelAsymptoticAccurate
      .setupPremise "952-965"
      "strong-coupling asymptotic is accurate for the selected moderate level",
    atomClaim .massiveResult .massiveStringDimensionPrediction
      .mainConclusion "942-970"
      "massive string state fixes an exact 2+nu operator dimension and the scoped strong-coupling growth prediction",

    atomClaim .massiveScope .massiveStateScopeAssessment .setupPremise
      "960-965, 978-1002"
      "arbitrarily high levels, operator identification, and leg factors remain outside established control",
    atomClaim .futureScope .futureProgramAssessment .setupPremise
      "799-828"
      "higher-point calculations are deferred while broader massless protection and multiplet coupling are expectations",
    atomClaim .legFactorOpen .massiveLegFactorObligation .intermediate
      "990-1002"
      "energy-dependent leg factors and alpha-prime corrections remain unresolved",
    atomClaim .highExcitationExcluded .arbitraryExcitationExcluded
      .intermediate "960-965"
      "the asymptotic formula is not claimed for arbitrarily excited strings",
    atomClaim .higherPointsDeferred .higherPointCalculationDeferred
      .intermediate "799-810, 999-1002"
      "three- and higher-point calculations needed for normalization and massive-state control remain future work",
    atomClaim .masslessProtectionExpectation
      .universalMasslessProtectionExpected .intermediate
      "812-826"
      "all massless vertex operators are expected to be protected by supersymmetry",
    atomClaim .multipletExtensionExpectation
      .supercurrentMultipletExtensionExpected .intermediate
      "812-820"
      "the supercurrent-multiplet coupling extension is expected to work from supersymmetry"
  ]

def argumentSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateD3Setup, premises := [], conclusion := .d3Setup,
      inference := .introduce, justification := .physicalPrinciple,
      sources := [source "452-482" "state the D3 near-horizon setup"] },
    { id := .stateBoundarySourceSetup, premises := [],
      conclusion := .sourceSetup, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [source "484-503, 640-672" "select boundary and regular bulk extension"] },
    { id := .proposeFunctionalEquality, premises := [],
      conclusion := .functionalProposal, inference := .transport,
      justification := .conjecture,
      sources := [source "427-439, 484-494, 659-672" "propose W=K=S"] },
    { id := .stateSourceGeneratingRole, premises := [],
      conclusion := .sourceGeneration, inference := .introduce,
      justification := .definition,
      sources := [source "492-508" "identify W as the connected generating functional"] },
    { id := .stateDifferentiationCalculation,
      premises := [],
      conclusion := .differentiationCalculation,
      inference := .computation, justification := .paperDerivation,
      sources := [source "520-525, 704-717" "differentiate the on-shell action"] },
    { id := .deriveSharedBoundaryDictionary,
      premises := [.d3Setup, .functionalProposal, .sourceGeneration,
        .differentiationCalculation],
      conclusion := .boundaryDictionary,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [source "484-525, 653-717" "assemble the source/action correlator prescription"
        .reconstructedStep] },
    { id := .stateLargeNScope, premises := [],
      conclusion := .largeNScope, inference := .approximation,
      justification := .controlledApproximation,
      sources := [source "505-519" "restrict the prescription to leading large N and strong coupling"] },
    { id := .deriveControlledApproximation,
      premises := [.boundaryDictionary, .largeNScope],
      conclusion := .controlledApproximation,
      inference := .approximation, justification := .logicalRule,
      sources := [source "505-519, 725-732" "derive the controlled correlator transfer"
        .reconstructedStep] },

    { id := .stateAsymptoticCalculation, premises := [],
      conclusion := .asymptoticCalculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "535-585" "calculate preserving asymptotic diffeomorphisms"] },
    { id := .deriveBoundaryConformalSymmetry,
      premises := [.asymptoticCalculation],
      conclusion := .conformalSymmetry, inference := .reduction,
      justification := .paperDerivation,
      sources := [source "579-587" "identify the boundary conformal Killing equation"] },

    { id := .stateMasslessSetup, premises := [],
      conclusion := .masslessSetup, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [source "612-672" "select the minimal massless scalar and coupled operator"] },
    { id := .stateMasslessFluxCalculation,
      premises := [],
      conclusion := .masslessCalculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "674-732" "evaluate the boundary flux and Fourier transform"] },
    { id := .deriveMasslessFluxFormula,
      premises := [.masslessCalculation],
      conclusion := .masslessFormula, inference := .computation,
      justification := .paperDerivation,
      sources := [source "704-732"
        "project equations (20)-(22) from the checked boundary-flux calculation"
        .reconstructedStep] },
    { id := .stateQuadraticScope, premises := [],
      conclusion := .quadraticScope, inference := .approximation,
      justification := .controlledApproximation,
      sources := [source "704-710, 799-810" "restrict the quadratic action to two-point data"] },
    { id := .deriveMasslessTwoPointScaling,
      premises := [.boundaryDictionary, .masslessSetup,
        .masslessCalculation, .masslessFormula, .quadraticScope],
      conclusion := .masslessResult, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "710-732, 822-828" "read off dimension and protected two-point scaling"
        .reconstructedStep] },

    { id := .stateStressSetup, premises := [],
      conclusion := .stressSetup, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [source "734-768" "select metric source, stress tensor, and polarized graviton"] },
    { id := .identifyGravitonWithMinimalScalar,
      premises := [],
      conclusion := .gravitonIdentification, inference := .reduction,
      justification := .paperDerivation,
      sources := [source "765-775" "reuse the minimal-scalar quadratic action"] },
    { id := .stateStressNormalization,
      premises := [],
      conclusion := .stressNormalization, inference := .computation,
      justification := .paperDerivation,
      sources := [source "734-779" "compare the computed component with the conformal tensor form"] },
    { id := .deriveCentralCharge,
      premises := [.conformalSymmetry, .masslessResult, .stressSetup,
        .gravitonIdentification, .stressNormalization],
      conclusion := .centralChargeResult,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [source "769-779" "assemble the central-charge conclusion"
        .reconstructedStep] },
    { id := .importAbsorptionComparison,
      premises := [],
      conclusion := .absorptionAgreement, inference := .evidentialSupport,
      justification := .importedResult,
      sources := [source "781-797" "compare with earlier full-geometry absorption results"] },

    { id := .statePartialWaveCalculation, premises := [],
      conclusion := .partialWaveCalculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "836-870" "solve the higher partial-wave equation and evaluate flux"] },
    { id := .deriveProtectedPartialWaveDimensions,
      premises := [.boundaryDictionary, .partialWaveCalculation],
      conclusion := .partialWaveResult, inference := .computation,
      justification := .paperDerivation,
      sources := [source "871-881" "read off dimension 4+l and equality with bare dimension"] },

    { id := .stateMassiveWaveCalculation,
      premises := [],
      conclusion := .massiveCalculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "883-950" "solve the massive throat equation and read off 2+nu"] },
    { id := .deriveMassiveStringSourceFormula,
      premises := [.massiveCalculation],
      conclusion := .massiveFormula, inference := .computation,
      justification := .paperDerivation,
      sources := [source "883-951"
        "project the displayed massive-string formula chain from the checked wave calculation"
        .reconstructedStep] },
    { id := .stateStrongCouplingApproximation,
      premises := [],
      conclusion := .dimensionApproximation, inference := .approximation,
      justification := .controlledApproximation,
      sources := [source "952-965" "take the large-coupling leading dimension"] },
    { id := .restrictToModerateLevel, premises := [],
      conclusion := .moderateLevel, inference := .approximation,
      justification := .controlledApproximation,
      sources := [source "960-965" "restrict to moderately excited states"] },
    { id := .stateAsymptoticAccuracy,
      premises := [],
      conclusion := .accurateAsymptotic, inference := .approximation,
      justification := .controlledApproximation,
      sources := [source "952-965" "apply the strong-coupling asymptotic in its stated scope"] },
    { id := .deriveMassiveDimensionPrediction,
      premises := [.boundaryDictionary, .massiveCalculation,
        .massiveFormula, .dimensionApproximation, .moderateLevel,
        .accurateAsymptotic],
      conclusion := .massiveResult, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "942-970" "derive exact radial-index dimension and scoped leading growth"
        .reconstructedStep] },

    { id := .stateMassiveScopeAssessment, premises := [],
      conclusion := .massiveScope, inference := .introduce,
      justification := .openObligation,
      sources := [source "960-965, 978-1002" "record massive-state limitations"] },
    { id := .stateFutureProgramAssessment, premises := [],
      conclusion := .futureScope, inference := .introduce,
      justification := .openObligation,
      sources := [source "799-828" "record deferred higher-point program and expectations"] },
    { id := .retainLegFactorObligation, premises := [.massiveScope],
      conclusion := .legFactorOpen, inference := .obstruction,
      justification := .openObligation,
      sources := [source "990-1002" "retain the unresolved leg-factor issue"] },
    { id := .excludeArbitraryExcitation, premises := [.massiveScope],
      conclusion := .highExcitationExcluded, inference := .obstruction,
      justification := .controlledApproximation,
      sources := [source "960-965" "exclude arbitrarily excited levels from the claimed scope"] },
    { id := .retainHigherPointDeferral,
      premises := [.massiveScope, .futureScope],
      conclusion := .higherPointsDeferred, inference := .obstruction,
      justification := .deferredCalculation,
      sources := [source "799-810, 999-1002" "retain three- and higher-point calculations as future work"] },
    { id := .recordMasslessProtectionExpectation,
      premises := [.futureScope], conclusion := .masslessProtectionExpectation,
      inference := .logicalComposition, justification := .authorExpectation,
      sources := [source "822-826" "expect universal protection of massless vertex operators"] },
    { id := .recordMultipletExtensionExpectation,
      premises := [.futureScope], conclusion := .multipletExtensionExpectation,
      inference := .logicalComposition, justification := .authorExpectation,
      sources := [source "812-820" "expect the supercurrent-multiplet extension to work"] }
  ]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Gubser-Klebanov-Polyakov 1998"
    sources := [source "245-264" "abstract and main claims"]
    claims := claims
    steps := argumentSteps
    mainConclusion := .massiveResult }

def boundaryDictionaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryDictionary
    kind := .proposalAndControlledApproximation
    dependsOn := []
    steps :=
      [.stateD3Setup, .stateBoundarySourceSetup,
       .proposeFunctionalEquality, .stateSourceGeneratingRole,
       .stateDifferentiationCalculation, .deriveSharedBoundaryDictionary,
       .stateLargeNScope, .deriveControlledApproximation]
    outputs :=
      [.functionalProposal, .boundaryDictionary,
       .largeNScope, .controlledApproximation] }

def asymptoticSymmetryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .asymptoticSymmetry
    kind := .symmetryDerivation
    dependsOn := []
    steps :=
      [.stateAsymptoticCalculation, .deriveBoundaryConformalSymmetry]
    outputs := [.conformalSymmetry] }

def masslessScalarRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .masslessScalar
    kind := .semiclassicalCalculation
    dependsOn := [.boundaryDictionary]
    steps :=
      [.stateMasslessSetup, .stateMasslessFluxCalculation,
       .deriveMasslessFluxFormula, .stateQuadraticScope,
       .deriveMasslessTwoPointScaling]
    outputs := [.masslessFormula, .masslessResult, .quadraticScope] }

def stressTensorRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stressTensor
    kind := .stressTensorNormalization
    dependsOn := [.asymptoticSymmetry, .masslessScalar]
    steps :=
      [.stateStressSetup, .identifyGravitonWithMinimalScalar,
       .stateStressNormalization, .deriveCentralCharge]
    outputs := [.centralChargeResult] }

def absorptionCheckRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .absorptionCheck
    kind := .importedComparison
    dependsOn := []
    steps := [.importAbsorptionComparison]
    outputs := [.absorptionAgreement] }

def higherPartialWavesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherPartialWaves
    kind := .spectrumCalculation
    dependsOn := [.boundaryDictionary]
    steps :=
      [.statePartialWaveCalculation,
       .deriveProtectedPartialWaveDimensions]
    outputs := [.partialWaveResult] }

def massiveStringsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .massiveStrings
    kind := .scopedPrediction
    dependsOn := [.boundaryDictionary]
    steps :=
      [.stateMassiveWaveCalculation,
       .deriveMassiveStringSourceFormula,
       .stateStrongCouplingApproximation,
       .restrictToModerateLevel, .stateAsymptoticAccuracy,
       .deriveMassiveDimensionPrediction]
    outputs := [.massiveFormula, .massiveResult] }

def programScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .programScope
    kind := .qualifiedOutlook
    dependsOn := []
    steps :=
      [.stateMassiveScopeAssessment, .stateFutureProgramAssessment,
       .retainLegFactorObligation, .excludeArbitraryExcitation,
       .retainHigherPointDeferral,
       .recordMasslessProtectionExpectation,
       .recordMultipletExtensionExpectation]
    outputs :=
      [.legFactorOpen, .highExcitationExcluded,
       .higherPointsDeferred, .masslessProtectionExpectation,
       .multipletExtensionExpectation] }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes :=
      [boundaryDictionaryRoute, asymptoticSymmetryRoute,
       masslessScalarRoute, stressTensorRoute, absorptionCheckRoute,
       higherPartialWavesRoute, massiveStringsRoute,
       programScopeRoute] }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    boundaryDictionaryRoute.dependsOn = [] ∧
      asymptoticSymmetryRoute.dependsOn = [] ∧
      masslessScalarRoute.dependsOn = [.boundaryDictionary] ∧
      stressTensorRoute.dependsOn =
        [.asymptoticSymmetry, .masslessScalar] ∧
      absorptionCheckRoute.dependsOn = [] ∧
      higherPartialWavesRoute.dependsOn = [.boundaryDictionary] ∧
      massiveStringsRoute.dependsOn = [.boundaryDictionary] ∧
      programScopeRoute.dependsOn = [] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds boundaryDictionaryRoute = [] ∧
      routedArgument.routeDependencyIds asymptoticSymmetryRoute = [] ∧
      routedArgument.routeDependencyIds masslessScalarRoute =
        [.boundaryDictionary] ∧
      routedArgument.routeDependencyIds stressTensorRoute =
        [.asymptoticSymmetry, .masslessScalar, .boundaryDictionary] ∧
      routedArgument.routeDependencyIds absorptionCheckRoute = [] ∧
      routedArgument.routeDependencyIds higherPartialWavesRoute =
        [.boundaryDictionary] ∧
      routedArgument.routeDependencyIds massiveStringsRoute =
        [.boundaryDictionary] ∧
      routedArgument.routeDependencyIds programScopeRoute = [] := by
  native_decide

theorem route_order_is_valid :
    routedArgument.routeOrderValid = true := by native_decide

theorem route_outputs_are_produced :
    routedArgument.routeOutputsProduced = true := by native_decide

theorem reductio_scopes_are_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by native_decide

theorem route_outputs_discharge_temporary_assumptions :
    routedArgument.routeOutputsDischargeTemporaryAssumptions = true := by
  native_decide

-- Proposal, calculation, scope, evidence, and outlook claims are source
-- contracts. Result steps below apply them to checked premise bundles.
theorem boundary_and_massless_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateD3Setup =
        some ([], .d3Setup) ∧
      argument.stepRule? .stateBoundarySourceSetup =
        some ([], .sourceSetup) ∧
      argument.stepRule? .proposeFunctionalEquality =
        some ([], .functionalProposal) ∧
      argument.stepRule? .stateSourceGeneratingRole =
        some ([], .sourceGeneration) ∧
      argument.stepRule? .stateDifferentiationCalculation =
        some ([], .differentiationCalculation) ∧
      argument.stepRule? .stateLargeNScope =
        some ([], .largeNScope) ∧
      argument.stepRule? .stateAsymptoticCalculation =
        some ([], .asymptoticCalculation) ∧
      argument.stepRule? .stateMasslessSetup =
        some ([], .masslessSetup) ∧
      argument.stepRule? .stateMasslessFluxCalculation =
        some ([], .masslessCalculation) ∧
      argument.stepRule? .stateQuadraticScope =
        some ([], .quadraticScope) := by
  native_decide

theorem stress_and_spectrum_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateStressSetup =
        some ([], .stressSetup) ∧
      argument.stepRule? .identifyGravitonWithMinimalScalar =
        some ([], .gravitonIdentification) ∧
      argument.stepRule? .stateStressNormalization =
        some ([], .stressNormalization) ∧
      argument.stepRule? .importAbsorptionComparison =
        some ([], .absorptionAgreement) ∧
      argument.stepRule? .statePartialWaveCalculation =
        some ([], .partialWaveCalculation) ∧
      argument.stepRule? .stateMassiveWaveCalculation =
        some ([], .massiveCalculation) ∧
      argument.stepRule? .stateStrongCouplingApproximation =
        some ([], .dimensionApproximation) ∧
      argument.stepRule? .restrictToModerateLevel =
        some ([], .moderateLevel) ∧
      argument.stepRule? .stateAsymptoticAccuracy =
        some ([], .accurateAsymptotic) := by
  native_decide

theorem scope_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateMassiveScopeAssessment =
        some ([], .massiveScope) ∧
      argument.stepRule? .stateFutureProgramAssessment =
        some ([], .futureScope) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveSharedBoundaryDictionary =
        some ([.d3Setup, .functionalProposal, .sourceGeneration,
          .differentiationCalculation], .boundaryDictionary) ∧
      argument.stepRule? .deriveControlledApproximation =
        some ([.boundaryDictionary, .largeNScope],
          .controlledApproximation) ∧
      argument.stepRule? .deriveBoundaryConformalSymmetry =
        some ([.asymptoticCalculation], .conformalSymmetry) ∧
      argument.stepRule? .deriveMasslessFluxFormula =
        some ([.masslessCalculation], .masslessFormula) ∧
      argument.stepRule? .deriveMasslessTwoPointScaling =
        some ([.boundaryDictionary, .masslessSetup,
          .masslessCalculation, .masslessFormula, .quadraticScope],
          .masslessResult) ∧
      argument.stepRule? .deriveCentralCharge =
        some ([.conformalSymmetry, .masslessResult, .stressSetup,
          .gravitonIdentification, .stressNormalization],
          .centralChargeResult) ∧
      argument.stepRule? .deriveProtectedPartialWaveDimensions =
        some ([.boundaryDictionary, .partialWaveCalculation],
          .partialWaveResult) ∧
      argument.stepRule? .deriveMassiveStringSourceFormula =
        some ([.massiveCalculation], .massiveFormula) ∧
      argument.stepRule? .deriveMassiveDimensionPrediction =
        some ([.boundaryDictionary, .massiveCalculation,
          .massiveFormula, .dimensionApproximation, .moderateLevel,
          .accurateAsymptotic],
          .massiveResult) ∧
      argument.stepRule? .retainLegFactorObligation =
        some ([.massiveScope], .legFactorOpen) ∧
      argument.stepRule? .excludeArbitraryExcitation =
        some ([.massiveScope], .highExcitationExcluded) ∧
      argument.stepRule? .retainHigherPointDeferral =
        some ([.massiveScope, .futureScope], .higherPointsDeferred) ∧
      argument.stepRule? .recordMasslessProtectionExpectation =
        some ([.futureScope], .masslessProtectionExpectation) ∧
      argument.stepRule? .recordMultipletExtensionExpectation =
        some ([.futureScope], .multipletExtensionExpectation) := by
  repeat' constructor

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .masslessResult .deriveSharedBoundaryDictionary ∧
      argument.ClaimReliesOnStep
        .masslessResult .deriveMasslessFluxFormula ∧
      argument.ClaimReliesOnStep
        .centralChargeResult .deriveBoundaryConformalSymmetry ∧
      argument.ClaimReliesOnStep
        .centralChargeResult .deriveMasslessTwoPointScaling ∧
      argument.ClaimReliesOnStep
        .partialWaveResult .deriveSharedBoundaryDictionary ∧
      argument.ClaimReliesOnStep
        .massiveResult .deriveSharedBoundaryDictionary ∧
      argument.ClaimReliesOnStep
        .massiveResult .deriveMassiveStringSourceFormula := by
  native_decide

theorem generating_functional_retains_conjecture_status :
    argument.claimDependsOnJustification
      .functionalProposal .conjecture = true := by native_decide

theorem controlled_correlator_retains_approximation_status :
    argument.claimDependsOnJustification
      .controlledApproximation .controlledApproximation = true := by
  native_decide

theorem stress_tensor_result_does_not_rely_on_imported_absorption_evidence :
    argument.claimDependsOnJustification
      .centralChargeResult .importedResult = false := by native_decide

theorem absorption_check_retains_imported_evidence :
    argument.claimDependsOnJustification
      .absorptionAgreement .importedResult = true := by native_decide

theorem absorption_check_is_independent_imported_evidence :
    absorptionCheckRoute.dependsOn = [] ∧
      argument.stepRule? .importAbsorptionComparison =
        some ([], .absorptionAgreement) := by
  native_decide

theorem massive_prediction_retains_controlled_approximation :
    argument.claimDependsOnJustification
      .massiveResult .controlledApproximation = true := by native_decide

theorem leg_factor_issue_remains_an_open_obligation :
    argument.claimDependsOnJustification
      .legFactorOpen .openObligation = true := by native_decide

theorem universal_massless_protection_remains_an_expectation :
    argument.claimDependsOnJustification
      .masslessProtectionExpectation .authorExpectation = true := by
  native_decide

end PhysicsLogic.Papers.GubserKlebanovPolyakov1998
