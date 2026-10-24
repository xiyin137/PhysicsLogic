import PhysicsLogic.Logic.Route

/-!
# Evans-Coleman 1994 Source Map

Auxiliary provenance and route order for the paper-local radiation-fluid
collapse formalization. The numerical threshold route, local self-similar
construction, intermediate asymptotic, and qualified interpretations remain
logically distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994

open PhysicsLogic.Logic

inductive Atom where
  | thresholdSetup
  | thresholdOutcomeCalculation
  | massScalingCalculation
  | vanishingMassBridge
  | establishedCriticalScaling
  | selfSimilarConstructionSetup
  | selfSimilarConstructionCalculation
  | sonicCharacteristic
  | notAsymptoticallyFlat
  | localSimilarityScopeBridge
  | localSelfSimilarResult
  | intermediateAsymptoticCalculation
  | intermediateAsymptoticResult
  | criticalContinuationExpectation
  | noncriticalNonpersistence
  | curvatureCalculation
  | indexCalibration
  | lapseCalculation
  | singularityLimits
  | observerTransport
  | observedRedshift
  | qualifiedSingularityInterpretation
  | criticalSetMeasureZeroExpectation
  | crossModelExponentInterpretation
  | completePaperConclusions
deriving DecidableEq, Repr

inductive ClaimId where
  | thresholdSetup
  | outcomeCalculation
  | massCalculation
  | limitBridge
  | criticalScaling
  | similaritySetup
  | similarityCalculation
  | sonicCharacteristic
  | notAsymptoticallyFlat
  | localScopeBridge
  | localSimilarityResult
  | intermediateCalculation
  | intermediateResult
  | criticalContinuationExpectation
  | noncriticalNonpersistence
  | curvatureCalculation
  | indexCalibration
  | lapseCalculation
  | singularityLimits
  | observerTransport
  | observedRedshift
  | singularityInterpretation
  | measureZeroExpectation
  | exponentInterpretation
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateThresholdSetup
  | calculateThresholdOutcomes
  | fitBlackHoleMassScaling
  | stateVanishingMassBridge
  | inferCriticalScaling
  | stateSimilaritySetup
  | calculateSelfSimilarSolution
  | deriveSonicCharacteristic
  | retainNonAsymptoticFlatness
  | stateLocalScopeBridge
  | inferLocalSimilarityResult
  | calculateIntermediateAsymptotic
  | inferIntermediateAsymptotic
  | retainCriticalContinuationExpectation
  | deriveNoncriticalNonpersistence
  | importCurvatureCalculation
  | stateIndexCalibration
  | importLapseCalculation
  | deriveSingularityLimits
  | stateObserverTransport
  | deriveObservedRedshift
  | retainQualifiedSingularityInterpretation
  | retainMeasureZeroExpectation
  | retainCrossModelExponentInterpretation
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | thresholdScaling
  | localSelfSimilarConstruction
  | intermediateAsymptotics
  | qualifiedSingularity
  | crossModelExponent
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | numericalThresholdAndMassFit
  | regularSelfSimilarConstruction
  | localIntermediateAttractor
  | singularityScopeInterpretation
  | crossMatterExponentInterpretation
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "C. R. Evans and J. S. Coleman, Observation of Critical Phenomena and Self-Similarity in the Gravitational Collapse of Radiation Fluid, Physical Review Letters 72, 1782-1785 (1994)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .thresholdSetup .thresholdSetup .setupPremise
      [journalPage "1782-1783"
        "select spherical collapse of a perfect radiation fluid with p=(gamma-1)rho and gamma=4/3, retain the printed Gaussian density family, M=eta r0/2 and eta=2M/r0, then choose a scale-free local regime and numerically bracketed critical strength"],
    paperClaim .outcomeCalculation .thresholdOutcomeCalculation .intermediate
      [journalPage "1782-1783"
        "numerically obtain dispersal below the critical strength and black-hole formation above it"
        .reconstructedStep],
    paperClaim .massCalculation .massScalingCalculation .intermediate
      [journalPage "1783, Fig. 3"
        "retain the reported fit labels eta_c=1.018828234, K=3.27, and beta=0.36, the approximate minimum mass fraction 0.001, the finite two-decade range, and independent 0.0033 and 0.001 grid spacings; interpreting them as physical parameter estimates requires separate error budgets, not exact grid residuals or measured out-of-range failure"
        .reconstructedStep],
    paperClaim .limitBridge .vanishingMassBridge .intermediate
      [journalPage "1782-1783, equation (8) and Fig. 3"
        "reconstruct one common relative-error bound down to the actual threshold and a family of positive-mass black-hole realizations; finite numerical fits do not establish these continuum extrapolation premises"
        .reconstructedStep],
    paperClaim .criticalScaling .establishedCriticalScaling .evidence
      [journalPage "1782-1783"
        "derive the actual one-sided mass limit and arbitrarily small positive black-hole masses conditionally on continuum control and physical realization; retain the finite fit report without importing the independent self-similar ODE construction"
        .reconstructedStep],

    paperClaim .similaritySetup .selfSimilarConstructionSetup .setupPremise
      [journalPage "1783"
        "select the actual four profile functions with n>0, C>0, gamma=4/3, and xi=r/[C(-t)^n]; bind the selected index and retain radial-metric convergence to one as a necessary condition for asymptotic flatness; no solved profile, regularity, or reported numerical value is assumed in setup"
        .reconstructedStep],
    paperClaim .similarityCalculation .selfSimilarConstructionCalculation
      .intermediate
      [journalPage "1783-1784"
        "use the four reconstructed ODEs, an explicit PDE-ODE reduction obligation, actual center and similarity-boundary regularity, xi=1 acoustic sonic-point regularity, and exterior profile limits; retain reported n approximately 1.1485, distinct from black-hole mass exponent beta approximately 0.36; calibration budgets compare actual parameters with those approximations, without claiming exact numerals or uniqueness of the admissible index"
        .reconstructedStep],
    paperClaim .notAsymptoticallyFlat .notAsymptoticallyFlat .intermediate
      [journalPage "1783-1784"
        "derive failure of asymptotic flatness from the actual metric tail, its explicit error budget, and a margin excluding unity; the source reports a(infinity) approximately 1.07 and m(r)/r approximately 0.0596; the mass tail is calculated from that same metric, not independently fixed to its rounded label"
        .reconstructedStep],
    paperClaim .sonicCharacteristic .sonicCharacteristic .mainConclusion
      [journalPage "1783-1784, sonic-point paragraph and printed fluid equations"
        "differentiate the actual energy, volume, momentum, and pressure fluxes in density and U=a U^r, freezing the metric at the selected fluid point; identify the xi=1 similarity surface with the incoming root of that fluid principal block and retain a nonzero principal amplitude; this is a checked reconstruction, not a printed Jacobian calculation, a full Einstein principal symbol, or a smooth-crossing/eigenvalue proof"
        .reconstructedStep],
    paperClaim .localScopeBridge .localSimilarityScopeBridge .intermediate
      [journalPage "1784"
        "retain the author's anticipation as convergence of the selected critical evolution's four rescaled fields to the same constructed profile at every fixed positive xi in common polar coordinates; pointwise convergence is a reconstruction, not a supplied uniform topology; non-asymptotic flatness does not establish this local correspondence"
        .reconstructedStep],
    paperClaim .localSimilarityResult .localSelfSimilarResult .mainConclusion
      [journalPage "1783-1784"
        "retain the selected profile's actual Cartesian-center, positive-radius t=0 boundary, and acoustic-sonic regularity together with the expected four-field limit of the selected critical evolution; C2 metric and C1 fluid extensions are a reconstructed regularity convention, not a supplied smoothness proof"
        .reconstructedStep],

    paperClaim .intermediateCalculation .intermediateAsymptoticCalculation
      .intermediate
      [journalPage "1784, Figs. 2-4"
        "compare nonempty finite samples of the radial metric actually plotted in Fig. 4 against the selected similarity function with explicit tolerances; retain an approximate r_1 approximately K|eta-eta_c|^beta fit, substantial scale separation, and a later actual field discrepancy at that same departure radius r_1; do not infer the three unplotted fields from the metric comparison"
        .reconstructedStep],
    paperClaim .intermediateResult .intermediateAsymptoticResult
      .mainConclusion
      [journalPage "1784"
        "derive an inhabited sampled intermediate window and time-ordered later mismatch at the inner departure scale for a nonzero actual parameter gap; finite departure does not establish permanent nonconvergence, and exact-critical continuation is a separate expectation"
        .reconstructedStep],
    paperClaim .criticalContinuationExpectation .criticalContinuationExpectation .mainConclusion
      [journalPage "1784-1785, rarefaction and closing paragraphs"
        "retain the precisely-critical continuation claim as an independent author expectation: all four dimensionless fields tend to the same selected profile at each fixed positive similarity coordinate, and only the critical strength has this persistence in a nonempty positive-parameter neighborhood; no uniform convergence estimate or critical-limit proof is supplied by the finite comparison"
        .reconstructedStep],
    paperClaim .noncriticalNonpersistence .noncriticalNonpersistence .mainConclusion
      [journalPage "1784-1785, only precisely-critical continuation claim"
        "exclude pointwise persistence for the selected noncritical evolution only after using the separate neighborhood-wide continuation expectation; a finite later discrepancy alone cannot exclude return to the profile"
        .reconstructedStep],

    paperClaim .curvatureCalculation .curvatureCalculation .intermediate
      [journalPage "1783-1784, paragraph following the regularity construction"
        "bind central density and lapse to radial limits of the selected profile; retain the lapse-defined inverse proper clock and the coordinate density and clock power scalings; construct the real metric two-jet from actual Cartesian metric derivatives with C2 regularity and inverse-metric coherence, bind the central Ricci-square invariant to its radial limit at the inverse clock, and separately import the pointwise radiation curvature identity; these inputs derive actual central density scaling in remaining proper time and the bound curvature limit"
        .reconstructedStep],
    paperClaim .indexCalibration .indexCalibration .intermediate
      [journalPage "1783-1784, reported similarity index"
        "a numerical interpretation of n approximately 1.1485 requires a separately supplied error bound small enough to keep the actual index above one; the Letter does not certify that bound"
        .reconstructedStep],
    paperClaim .lapseCalculation .lapseCalculation .intermediate
      [journalPage "1785, closing paragraph"
        "bind the boundary lapse to the t->0- limit of the same selected profile at each r>0; import its asymptotics with exponent 1-1/n for the selected actual index and an unspecified positive amplitude; neither n nor the lapse normalization is fixed to an exact printed decimal"
        .reconstructedStep],
    paperClaim .singularityLimits .singularityLimits .mainConclusion
      [journalPage "1783-1785"
        "derive Ricci-square divergence, vanishing boundary lapse, and positivity of the selected lapse exponent from the independent asymptotic calculations and calibration margin; retain the actual central-trace, proper-clock, density-readout, boundary-lapse, and selected-profile index bindings"
        .reconstructedStep],
    paperClaim .observerTransport .observerTransport .intermediate
      [journalPage "1785, closing lapse/redshift sentence"
        "reconstruct a sufficient missing transport condition: a C2 metric continuation matching the selected precritical profile, outgoing radial trajectories with actual position derivatives and both covector geodesic equations, emission at (0,r) and reception at a fixed positive areal radius, and finite positive coordinate-energy transfer divided by receiving lapse; endpoint data and boundary-lapse matching are derived, and future reception requires t>0 geometry; the Letter supplies no null-geodesic transport calculation"
        .reconstructedStep],
    paperClaim .observedRedshift .observedRedshift .mainConclusion
      [journalPage "1785, closing lapse/redshift sentence"
        "derive vanishing received-to-emitted measured frequency and divergent redshift conditionally on calibrated lapse asymptotics and the separate observer transport obligation; retain propagation in the selected metric continuation and reception after t=0; curvature divergence and nakedness are not premises"
        .reconstructedStep],
    paperClaim .singularityInterpretation
      .qualifiedSingularityInterpretation .intermediate
      [journalPage "1784-1785"
        "retain the qualified nakedness suggestion without using it as an input to the curvature or lapse limit deductions; no outgoing causal-visibility calculation is provided"],
    paperClaim .measureZeroExpectation .criticalSetMeasureZeroExpectation .intermediate
      [journalPage "1785, closing paragraph"
        "state the author's likely measure-zero expectation conditionally for an explicit critical-data set and a chosen reference measure; the Letter does not specify a measure on Cauchy data and fine tuning alone does not select one"
        .reconstructedStep],
    paperClaim .exponentInterpretation
      .crossModelExponentInterpretation .intermediate
      [journalPage "1785"
        "compare the approximately 0.36 radiation-fluid exponent and approximately 0.37 scalar-field exponent within a finite numerical tolerance without claiming a mathematically established universal exponent over all matter families"],
    paperClaim .completeResult .completePaperConclusions .mainConclusion
      [originalPaper "complete article"
        "assemble the certified source-valued threshold fit, sonic-regular nonflat similarity geometry, inhabited intermediate-scale hierarchy, qualified curvature-redshift evidence, and independent cross-model interpretation"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateThresholdSetup, premises := [],
      conclusion := .thresholdSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateThresholdOutcomes, premises := [],
      conclusion := .outcomeCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .fitBlackHoleMassScaling, premises := [],
      conclusion := .massCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateVanishingMassBridge, premises := [],
      conclusion := .limitBridge, inference := .introduce,
      justification := .conjecture },
    { id := .inferCriticalScaling,
      premises := [.thresholdSetup, .outcomeCalculation, .massCalculation,
        .limitBridge],
      conclusion := .criticalScaling, inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .stateSimilaritySetup, premises := [],
      conclusion := .similaritySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateSelfSimilarSolution,
      premises := [],
      conclusion := .similarityCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainNonAsymptoticFlatness,
      premises := [.similaritySetup, .similarityCalculation],
      conclusion := .notAsymptoticallyFlat, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveSonicCharacteristic,
      premises := [.similaritySetup, .similarityCalculation],
      conclusion := .sonicCharacteristic, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .stateLocalScopeBridge,
      premises := [],
      conclusion := .localScopeBridge, inference := .introduce,
      justification := .authorExpectation },
    { id := .inferLocalSimilarityResult,
      premises := [.similaritySetup, .similarityCalculation,
        .notAsymptoticallyFlat, .localScopeBridge],
      conclusion := .localSimilarityResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateIntermediateAsymptotic,
      premises := [],
      conclusion := .intermediateCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .inferIntermediateAsymptotic,
      premises := [.intermediateCalculation],
      conclusion := .intermediateResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainCriticalContinuationExpectation, premises := [],
      conclusion := .criticalContinuationExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveNoncriticalNonpersistence,
      premises := [.intermediateCalculation, .criticalContinuationExpectation],
      conclusion := .noncriticalNonpersistence, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .importCurvatureCalculation, premises := [],
      conclusion := .curvatureCalculation, inference := .computation,
      justification := .importedResult },
    { id := .stateIndexCalibration, premises := [],
      conclusion := .indexCalibration, inference := .introduce,
      justification := .openObligation },
    { id := .importLapseCalculation, premises := [],
      conclusion := .lapseCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveSingularityLimits,
      premises := [.curvatureCalculation, .indexCalibration, .lapseCalculation],
      conclusion := .singularityLimits, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateObserverTransport, premises := [],
      conclusion := .observerTransport, inference := .introduce,
      justification := .openObligation },
    { id := .deriveObservedRedshift,
      premises := [.indexCalibration, .lapseCalculation, .observerTransport],
      conclusion := .observedRedshift, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainQualifiedSingularityInterpretation, premises := [],
      conclusion := .singularityInterpretation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .retainMeasureZeroExpectation, premises := [],
      conclusion := .measureZeroExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainCrossModelExponentInterpretation, premises := [],
      conclusion := .exponentInterpretation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .assembleCompleteResult,
      premises := [.thresholdSetup, .massCalculation, .criticalScaling,
        .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
        .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
        .exponentInterpretation],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateThresholdSetup =>
      [journalPage "1782-1783"
        "state the radiation-fluid initial-value problem, printed Gaussian family and mass-strength normalization, and critical-strength search"]
  | .calculateThresholdOutcomes =>
      [journalPage "1782-1783, Fig. 2"
        "retain dispersal and impending-collapse evidence on horizon-avoiding polar slices; relating the finite enclosed-mass estimator to a final black-hole mass requires an explicit error budget"
        .reconstructedStep]
  | .fitBlackHoleMassScaling =>
      [journalPage "1783, Fig. 3"
        "fit the near-critical mass power law with explicit approximation budgets while keeping reported labels distinct from exact physical parameters"
        .reconstructedStep]
  | .stateVanishingMassBridge =>
      [journalPage "1782-1783, equation (8) and Fig. 3"
        "state common relative-error control and a positive physical family as conjectural continuum premises, not a supplied zero-mass limit or a consequence of finite fits"
        .reconstructedStep]
  | .inferCriticalScaling =>
      [journalPage "1782-1783" "assemble the threshold and mass-scaling result"
        .reconstructedStep]
  | .stateSimilaritySetup =>
      [journalPage "1783" "state the actual-profile ansatz and positive parameter domain, keeping its index unknown and all calculated outputs out of setup"
        .reconstructedStep]
  | .calculateSelfSimilarSolution =>
      [journalPage "1783-1784" "supply the actual reduced differential equations, a named reduction calculation, all three regularity conditions, exterior limits, and explicit calibration budgets; derive physical field equations and admissibility rather than assuming a calculated-solution label"
        .reconstructedStep]
  | .retainNonAsymptoticFlatness =>
      [journalPage "1784" "apply the calibrated exterior-metric margin and the necessary flat radial-tail condition to derive nonflatness"
        .reconstructedStep]
  | .deriveSonicCharacteristic =>
      [journalPage "1783-1784, sonic-point paragraph and printed fluid equations"
        "derive the density/orthonormal-velocity flux Jacobians, their two acoustic roots, and the selected incoming characteristic from positive profile fields and sonic alignment; no local critical-attractor expectation or curvature/redshift premise is used"
        .reconstructedStep]
  | .stateLocalScopeBridge =>
      [journalPage "1784, paragraph following the exterior asymptotics" "retain the explicitly anticipated local asymptotic representation as an author expectation, not a consequence of the nonflat exterior"]
  | .inferLocalSimilarityResult =>
      [journalPage "1783-1784" "combine construction and local scope while retaining all three actual field-regularity conditions, not only a calculated-solution label"
        .reconstructedStep]
  | .calculateIntermediateAsymptotic =>
      [journalPage "1784, Fig. 4 and its caption" "retain actual radial-metric sample comparisons, an approximate departure-scale fit with an explicit error budget, and a later metric discrepancy at the fitted actual departure radius; neither unplotted fluid agreement nor precise-critical persistence is supplied"]
  | .inferIntermediateAsymptotic =>
      [journalPage "1784" "construct an early observation in the separated scale window and a later mismatch at its inner departure scale; derive the nonzero parameter gap directly from the finite comparison input, without assuming local asymptotic relevance or a solved profile"
        .reconstructedStep]
  | .retainCriticalContinuationExpectation =>
      [journalPage "1784-1785" "record fixed-coordinate critical profile convergence as an expectation independent of the finite noncritical comparison"
        .reconstructedStep]
  | .deriveNoncriticalNonpersistence =>
      [journalPage "1784-1785" "apply the separate only-critical persistence expectation to the actual nonzero gap inside the selected parameter neighborhood"
        .reconstructedStep]
  | .importCurvatureCalculation =>
      [journalPage "1783-1784" "retain actual profile traces, a lapse-defined inverse clock, coordinate-time density and clock power scalings; the Ricci tensor uses actual metric derivatives and both inverse metrics, its central readout is a radial limit at the inverse clock, and the geometric radiation identity is a separate calculation input"
        .reconstructedStep]
  | .stateIndexCalibration =>
      [journalPage "1783-1784" "expose the missing certified error budget needed to interpret the reported index as an actual value above one"
        .reconstructedStep]
  | .importLapseCalculation =>
      [journalPage "1785" "retain the actual selected-profile boundary lapse as a negative-time limit, with its asymptotic free positive amplitude and selected actual index"
        .reconstructedStep]
  | .deriveSingularityLimits =>
      [journalPage "1783-1785" "deduce proper-time density scaling by clock reparameterization, then curvature and lapse limits; retain all field/clock bindings without any nakedness or measure-zero premise"
        .reconstructedStep]
  | .stateObserverTransport =>
      [journalPage "1785" "expose a metric continuation matching the selected precritical profile, actual photon coordinate derivatives and both covector geodesic equations, emission at t=0 and a fixed-radius receiver, and the additional energy-transfer and receiving-clock control needed for a measured redshift; endpoint nullness alone is not propagation between endpoints"
        .reconstructedStep]
  | .deriveObservedRedshift =>
      [journalPage "1785" "derive endpoint admissibility from actual photon kinematics and boundary-lapse matching from continuity of the selected continuation; compute frequency as minus the metric contraction with the normalized observer, factor the ratio into emitting lapse and transport, derive the two observed limits, and retain reception in t>0"
        .reconstructedStep]
  | .retainQualifiedSingularityInterpretation =>
      [journalPage "1784-1785" "retain only the qualified nakedness discussion, independently of the limit calculation"]
  | .retainMeasureZeroExpectation =>
      [journalPage "1785" "retain the measure-zero expectation for explicitly chosen measure data without promoting it to a consequence of sensitivity to initial conditions"
        .reconstructedStep]
  | .retainCrossModelExponentInterpretation =>
      [journalPage "1785" "retain the cross-model exponent comparison as interpretation, not proof"]
  | .assembleCompleteResult =>
      [originalPaper "complete article"
        "reopen the certified threshold setup and mass fit to retain the formula package, then assemble all scoped routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def thresholdRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thresholdScaling, kind := .numericalThresholdAndMassFit,
    dependsOn := [],
    steps := [.stateThresholdSetup, .calculateThresholdOutcomes,
      .fitBlackHoleMassScaling, .stateVanishingMassBridge,
      .inferCriticalScaling],
    outputs := [.thresholdSetup, .outcomeCalculation, .massCalculation,
      .limitBridge, .criticalScaling] }

def similarityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localSelfSimilarConstruction,
    kind := .regularSelfSimilarConstruction, dependsOn := [],
    steps := [.stateSimilaritySetup, .calculateSelfSimilarSolution,
      .retainNonAsymptoticFlatness, .deriveSonicCharacteristic, .stateLocalScopeBridge,
      .inferLocalSimilarityResult],
    outputs := [.similaritySetup, .similarityCalculation,
      .notAsymptoticallyFlat, .sonicCharacteristic, .localScopeBridge, .localSimilarityResult] }

def intermediateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .intermediateAsymptotics, kind := .localIntermediateAttractor,
    dependsOn := [],
    steps := [.calculateIntermediateAsymptotic,
      .inferIntermediateAsymptotic, .retainCriticalContinuationExpectation, .deriveNoncriticalNonpersistence],
    outputs := [.intermediateCalculation, .intermediateResult, .criticalContinuationExpectation,
      .noncriticalNonpersistence] }

def singularityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedSingularity, kind := .singularityScopeInterpretation,
    dependsOn := [],
    steps := [.importCurvatureCalculation, .stateIndexCalibration,
      .importLapseCalculation, .deriveSingularityLimits,
      .stateObserverTransport, .deriveObservedRedshift, .retainQualifiedSingularityInterpretation,
      .retainMeasureZeroExpectation],
    outputs := [.curvatureCalculation, .indexCalibration, .lapseCalculation,
      .singularityLimits, .observerTransport, .observedRedshift,
      .singularityInterpretation, .measureZeroExpectation] }

def exponentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .crossModelExponent, kind := .crossMatterExponentInterpretation,
    dependsOn := [], steps := [.retainCrossModelExponentInterpretation],
    outputs := [.exponentInterpretation] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperAssessment,
    dependsOn := [.thresholdScaling, .localSelfSimilarConstruction,
      .intermediateAsymptotics, .qualifiedSingularity,
      .crossModelExponent],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [thresholdRoute, similarityRoute, intermediateRoute, singularityRoute,
    exponentRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Evans-Coleman critical radiation-fluid collapse (1994)"
    sources := [originalPaper "complete original article" "original Physical Review Letters article and author TeX"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    thresholdRoute.dependsOn = [] /\
      similarityRoute.dependsOn = [] /\
      intermediateRoute.dependsOn = [] /\
      singularityRoute.dependsOn = [] /\
      exponentRoute.dependsOn = [] /\
      completeRoute.dependsOn =
        [.thresholdScaling, .localSelfSimilarConstruction,
          .intermediateAsymptotics, .qualifiedSingularity,
          .crossModelExponent] := by
  decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateThresholdOutcomes =
        some ([], .outcomeCalculation) /\
      argument.stepRule? .fitBlackHoleMassScaling =
        some ([], .massCalculation) /\
      argument.stepRule? .stateVanishingMassBridge =
        some ([], .limitBridge) /\
      argument.stepRule? .calculateSelfSimilarSolution =
        some ([], .similarityCalculation) /\
      argument.stepRule? .stateLocalScopeBridge =
        some ([], .localScopeBridge) /\
      argument.stepRule? .calculateIntermediateAsymptotic =
        some ([], .intermediateCalculation) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainNonAsymptoticFlatness =
        some ([.similaritySetup, .similarityCalculation], .notAsymptoticallyFlat) /\
      argument.stepRule? .deriveSonicCharacteristic =
        some ([.similaritySetup, .similarityCalculation], .sonicCharacteristic) /\
      argument.stepRule? .inferCriticalScaling =
        some ([.thresholdSetup, .outcomeCalculation, .massCalculation,
          .limitBridge], .criticalScaling) /\
      argument.stepRule? .inferLocalSimilarityResult =
        some ([.similaritySetup, .similarityCalculation,
          .notAsymptoticallyFlat, .localScopeBridge],
          .localSimilarityResult) /\
      argument.stepRule? .inferIntermediateAsymptotic =
        some ([.intermediateCalculation],
          .intermediateResult) /\
      argument.stepRule? .deriveNoncriticalNonpersistence =
        some ([.intermediateCalculation, .criticalContinuationExpectation], .noncriticalNonpersistence) /\
      argument.stepRule? .deriveSingularityLimits =
        some ([.curvatureCalculation, .indexCalibration, .lapseCalculation],
          .singularityLimits) /\
      argument.stepRule? .deriveObservedRedshift =
        some ([.indexCalibration, .lapseCalculation, .observerTransport],
          .observedRedshift) /\
      argument.stepRule? .assembleCompleteResult =
        some ([.thresholdSetup, .massCalculation, .criticalScaling,
          .localSimilarityResult, .sonicCharacteristic, .intermediateResult, .criticalContinuationExpectation, .noncriticalNonpersistence,
          .singularityLimits, .observedRedshift, .singularityInterpretation, .measureZeroExpectation,
          .exponentInterpretation],
          .completeResult) := by
  decide

theorem dependent_routes_consume_checked_outputs :
    argument.ClaimReliesOnStep
        .completeResult .stateThresholdSetup /\
      argument.ClaimReliesOnStep
        .completeResult .fitBlackHoleMassScaling /\
      argument.ClaimReliesOnStep
        .completeResult .inferCriticalScaling /\
      argument.ClaimReliesOnStep
        .completeResult .inferLocalSimilarityResult /\
      argument.ClaimReliesOnStep
        .completeResult .inferIntermediateAsymptotic := by
  decide

theorem scaling_result_retains_controlled_numerical_status :
    argument.ClaimReliesOnJustification
      .criticalScaling .controlledApproximation := by
  decide

theorem local_similarity_retains_calculation_and_scope_status :
    argument.ClaimReliesOnJustification
        .localSimilarityResult .controlledApproximation /\
      argument.ClaimReliesOnJustification
        .localSimilarityResult .physicalPrinciple /\
      argument.ClaimReliesOnJustification
        .localSimilarityResult .authorExpectation /\
      argument.ClaimReliesOnJustification .localScopeBridge .authorExpectation /\
      ¬ argument.ClaimReliesOnJustification .localScopeBridge .physicalPrinciple := by
  decide

theorem finite_comparison_does_not_inherit_local_scope_expectation :
    ¬ argument.ClaimReliesOnStep .intermediateResult .stateLocalScopeBridge /\
      ¬ argument.ClaimReliesOnStep .intermediateResult .inferLocalSimilarityResult /\
      ¬ argument.ClaimReliesOnStep .intermediateResult .calculateSelfSimilarSolution /\
      ¬ argument.ClaimReliesOnJustification .intermediateResult .authorExpectation := by
  decide

theorem sonic_characteristic_depends_on_construction_not_scope_expectation :
    argument.ClaimReliesOnStep .sonicCharacteristic .stateSimilaritySetup /\
      argument.ClaimReliesOnStep .sonicCharacteristic .calculateSelfSimilarSolution /\
      argument.ClaimReliesOnJustification .sonicCharacteristic .logicalRule /\
      ¬ argument.ClaimReliesOnStep .sonicCharacteristic .stateLocalScopeBridge /\
      ¬ argument.ClaimReliesOnJustification .sonicCharacteristic .authorExpectation /\
      ¬ argument.ClaimReliesOnStep .sonicCharacteristic .importCurvatureCalculation := by
  decide

theorem intermediate_result_retains_numerical_status :
    argument.ClaimReliesOnJustification
      .intermediateResult .controlledApproximation := by
  decide

theorem critical_continuation_is_not_a_finite_numerical_consequence :
    argument.ClaimReliesOnJustification .criticalContinuationExpectation .authorExpectation /\
      ¬ argument.ClaimReliesOnStep .criticalContinuationExpectation .calculateIntermediateAsymptotic /\
      ¬ argument.ClaimReliesOnStep .intermediateResult .retainCriticalContinuationExpectation /\
      ¬ argument.ClaimReliesOnJustification .intermediateResult .authorExpectation := by
  decide

theorem eventual_nonpersistence_inherits_the_only_critical_expectation :
    argument.ClaimReliesOnStep .noncriticalNonpersistence .calculateIntermediateAsymptotic /\
      argument.ClaimReliesOnStep .noncriticalNonpersistence .retainCriticalContinuationExpectation /\
      argument.ClaimReliesOnJustification .noncriticalNonpersistence .authorExpectation := by
  decide

theorem singularity_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .singularityInterpretation .interpretiveInference := by
  decide

theorem singularity_limits_use_calculations_and_calibration_not_interpretation :
    argument.ClaimReliesOnStep .singularityLimits .importCurvatureCalculation /\
      argument.ClaimReliesOnStep .singularityLimits .stateIndexCalibration /\
      argument.ClaimReliesOnStep .singularityLimits .importLapseCalculation /\
      ¬ argument.ClaimReliesOnStep .singularityLimits .retainQualifiedSingularityInterpretation /\
      ¬ argument.ClaimReliesOnStep .singularityLimits .retainMeasureZeroExpectation /\
      argument.ClaimReliesOnJustification .singularityLimits .openObligation /\
      ¬ argument.ClaimReliesOnJustification .singularityLimits .interpretiveInference := by
  decide

theorem critical_set_nullity_remains_an_expectation_not_a_limit_calculation :
    argument.ClaimReliesOnJustification .measureZeroExpectation .authorExpectation /\
      ¬ argument.ClaimReliesOnStep .measureZeroExpectation .deriveSingularityLimits := by
  decide

theorem observed_redshift_requires_transport_but_not_curvature_or_nakedness :
    argument.ClaimReliesOnStep .observedRedshift .stateObserverTransport /\
      argument.ClaimReliesOnStep .observedRedshift .stateIndexCalibration /\
      argument.ClaimReliesOnStep .observedRedshift .importLapseCalculation /\
      ¬ argument.ClaimReliesOnStep .observedRedshift .importCurvatureCalculation /\
      ¬ argument.ClaimReliesOnStep .observedRedshift .retainQualifiedSingularityInterpretation /\
      ¬ argument.ClaimReliesOnStep .observedRedshift .retainMeasureZeroExpectation /\
      argument.ClaimReliesOnJustification .observedRedshift .openObligation := by
  decide

theorem exponent_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .exponentInterpretation .interpretiveInference := by
  decide

end PhysicsLogic.Papers.EvansColeman1994
