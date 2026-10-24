import PhysicsLogic.Logic.Route

/-!
# Born 1926 Collision Paper Source Map

This auxiliary module records provenance and paper order for Max Born's
*Quantenmechanik der Stossvorgaenge*. The physical semantics live in
`PhysicsLogic.Papers.BornCollisions1926`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BornCollisions1926

open PhysicsLogic.Logic

inductive Atom where
  | interpretationTestScope
  | periodicSetup
  | periodicCalculation
  | periodicResult
  | continuumSetup
  | continuumCalculation
  | continuumResult
  | oneDimensionalSetup
  | asymptoticCalculation
  | fluxCalculation
  | oneDimensionalResult
  | directionalSetup
  | directionalCalculation
  | directionalFormula
  | directionalResult
  | elasticSetup
  | elasticCalculation
  | elasticResult
  | inelasticSetup
  | inelasticCalculation
  | inelasticFormula
  | inelasticResult
  | thresholdSetup
  | belowFirstThreshold
  | aboveFirstThreshold
  | thresholdCalculation
  | thresholdResult
  | dipoleSetup
  | dipoleCalculation
  | dipoleResult
  | evidenceSetup
  | evidenceAssessment
  | evidenceResult
  | conservationRestrictedChannelScope
  | interpretationSetup
  | interpretationAssessment
  | interpretationResult
  | radiationSetup
  | radiationOpen
  | radiationResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | interpretationTestScope
  | periodicSetup
  | periodicCalculation
  | periodicResult
  | continuumSetup
  | continuumCalculation
  | continuumResult
  | oneDimensionalSetup
  | asymptoticCalculation
  | fluxCalculation
  | oneDimensionalResult
  | directionalSetup
  | directionalCalculation
  | directionalFormula
  | directionalResult
  | elasticSetup
  | elasticCalculation
  | elasticResult
  | inelasticSetup
  | inelasticCalculation
  | inelasticFormula
  | inelasticResult
  | thresholdSetup
  | belowFirstThreshold
  | aboveFirstThreshold
  | thresholdCalculation
  | thresholdResult
  | dipoleSetup
  | dipoleCalculation
  | dipoleResult
  | evidenceSetup
  | evidenceAssessment
  | evidenceResult
  | conservationRestrictedChannelScope
  | interpretationSetup
  | interpretationAssessment
  | interpretationResult
  | radiationSetup
  | radiationOpen
  | radiationResult
  | completePaperResult
deriving DecidableEq, Repr

inductive StepId where
  | stateInterpretationTestScope
  | statePeriodicSetup
  | supplyPeriodicCalculation
  | derivePeriodicResult
  | stateContinuumSetup
  | supplyContinuumCalculation
  | deriveContinuumResult
  | stateOneDimensionalSetup
  | supplyAsymptoticCalculation
  | supplyFluxCalculation
  | deriveOneDimensionalResult
  | stateDirectionalSetup
  | supplyDirectionalCalculation
  | deriveDirectionalFormula
  | deriveDirectionalResult
  | stateElasticSetup
  | supplyElasticCalculation
  | deriveElasticResult
  | stateInelasticSetup
  | supplyInelasticCalculation
  | deriveInelasticFormula
  | deriveInelasticResult
  | stateThresholdSetup
  | stateBelowFirstThreshold
  | stateAboveFirstThreshold
  | supplyThresholdCalculation
  | deriveThresholdResult
  | stateDipoleSetup
  | supplyDipoleCalculation
  | deriveDipoleResult
  | stateEvidenceSetup
  | supplyEvidenceAssessment
  | deriveEvidenceResult
  | stateConservationRestrictedChannelScope
  | stateInterpretationSetup
  | supplyInterpretationAssessment
  | deriveInterpretationResult
  | stateRadiationSetup
  | stateRadiationOpen
  | deriveRadiationResult
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | interpretationTestScope
  | periodicFrequencies
  | continuumFrequencies
  | oneDimensionalFlux
  | directionalScattering
  | elasticScattering
  | inelasticTransition
  | thresholdStructure
  | dipoleAssessment
  | qualifiedEvidence
  | practicalIndeterminism
  | openRadiationExtension
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | openNonstationaryDecisiveTest
  | normalizedDiscreteWeights
  | continuumCellLimit
  | asymptoticFluxBalance
  | sphericalDirectionalWeight
  | elasticBornApproximation
  | inelasticChannelReduction
  | energyThresholdClassification
  | qualifiedDipoleComparison
  | diffractionEvidenceAssessment
  | probabilisticInterpretation
  | expectedButOpenExtension
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "M. Born, Quantenmechanik der Stossvorgaenge, Zeitschrift fuer Physik 38, 803-827 (1926)"
    locator := locator
    relation := relation }

def journalPages
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal pp. " ++ pages ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (source : SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := [source] }

def paperStep
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind) (justification : JustificationStatus)
    (source : SourceRef) : ArgumentStep StepId ClaimId :=
  { id := id, premises := premises, conclusion := conclusion,
    inference := inference, justification := justification,
    sources := [source] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .interpretationTestScope .interpretationTestScope
      .intermediate
      (journalPages "804-805, introduction"
        "periodic processes are unsuitable, the present aperiodic stationary collisions are only a partial test, and the decisive nonstationary interference question remains open"),
    paperClaim .periodicSetup .periodicSetup .setupPremise
      (journalPages "805-806, section 1"
        "normalized complete stationary-state expansion"),
    paperClaim .periodicCalculation .periodicCalculation .intermediate
      (journalPages "805-806, equations (3)-(8)"
        "calculate the individual frequency weight |c_n|^2, additive frequency, and mean-energy relation"
        .reconstructedStep),
    paperClaim .periodicResult .periodicResult .mainConclusion
      (journalPages "805-806, section 1"
        "discrete amplitudes define ensemble state frequencies"),
    paperClaim .continuumSetup .continuumSetup .setupPremise
      (journalPages "806-809, section 2"
        "aperiodic free motion, mean normalization, and stationary current"),
    paperClaim .continuumCalculation .continuumCalculation .intermediate
      (journalPages "806-809, equations (2)-(9)"
        "finite periodic limit, phase-space cell, and continuum coefficient norm-square weight calculation"
        .reconstructedStep),
    paperClaim .continuumResult .continuumResult .mainConclusion
      (journalPages "808-809, section 2"
        "continuum coefficient weight gives momentum frequency"),
    paperClaim .oneDimensionalSetup .oneDimensionalSetup .setupPremise
      (journalPages "809-811, section 3"
        "short-range one-dimensional potential with one incoming and two outgoing channels"),
    paperClaim .asymptoticCalculation .asymptoticCalculation .intermediate
      (journalPages "809-811, equations (4)-(12)"
        "convergent iteration and incoming-to-outgoing amplitude calculation"
        .reconstructedStep),
    paperClaim .fluxCalculation .fluxCalculation .intermediate
      (journalPages "811-813, section 4"
        "wave-energy flux identity and intensity splitting"
        .reconstructedStep),
    paperClaim .oneDimensionalResult .oneDimensionalResult .mainConclusion
      (journalPages "812-813, equations (6)-(7)"
        "reflection and transmission probabilities sum to one"),
    paperClaim .directionalSetup .directionalSetup .setupPremise
      (journalPages "813-816, section 5"
        "three-dimensional free stationary motion and selected direction"),
    paperClaim .directionalCalculation .directionalCalculation .intermediate
      (journalPages "815-816, equations (17)-(19)"
        "spherical asymptotic and directional intensity calculation"
        .reconstructedStep),
    paperClaim .directionalFormula .directionalFormula .intermediate
      (journalPages "816, equation (19)"
        "retain the displayed norm-square amplitude times solid-angle directional-frequency value"),
    paperClaim .directionalResult .directionalResult .mainConclusion
      (journalPages "815-816, equation (19)"
        "direction-dependent intensity gives particle frequency per solid angle"),
    paperClaim .elasticSetup .elasticSetup .setupPremise
      (journalPages "816-819, section 6"
        "elastic potential scattering and iterative approximation"),
    paperClaim .elasticCalculation .elasticCalculation .intermediate
      (journalPages "816-819, equations (6)-(13)"
        "asymptotic elastic amplitude and value-level equation-(11) squared directional probability"
        .reconstructedStep),
    paperClaim .elasticResult .elasticResult .mainConclusion
      (journalPages "818-819, equations (10)-(13)"
        "elastic scattering probability and particle-number conservation"),
    paperClaim .inelasticSetup .inelasticSetup .setupPremise
      (journalPages "819-821, section 7"
        "electron-atom system, stationary atomic spectrum, and interaction matrix element"),
    paperClaim .inelasticCalculation .inelasticCalculation .intermediate
      (journalPages "820-822, equations (6)-(10)"
        "channel equation, energy shift, amplitude, and transition-weight calculation"
        .reconstructedStep),
    paperClaim .inelasticFormula .inelasticFormula .intermediate
      (journalPages "822, equations (9)-(10)"
        "retain outgoing channel energy, wave-number, and pi-squared amplitude-norm transition-probability values"),
    paperClaim .inelasticResult .inelasticResult .mainConclusion
      (journalPages "821-822, equations (9)-(10)"
        "each atomic transition receives an energy-shifted probability function"),
    paperClaim .thresholdSetup .thresholdSetup .setupPremise
      (journalPages "822-823, section 8"
        "ordered atomic energy levels and selected first excitation channel"),
    paperClaim .belowFirstThreshold .belowFirstThreshold .setupPremise
      (journalPages "822-823, section 8"
        "incident energy below first excitation threshold"),
    paperClaim .aboveFirstThreshold .aboveFirstThreshold .setupPremise
      (journalPages "822-823, section 8"
        "incident energy between first and second excitation thresholds"),
    paperClaim .thresholdCalculation .thresholdCalculation .intermediate
      (journalPages "822-823, section 8"
        "classification of below-threshold, newly open excitation, and de-excitation channels"
        .reconstructedStep),
    paperClaim .thresholdResult .thresholdResult .mainConclusion
      (journalPages "822-823, section 8"
        "elastic-only scattering below threshold and selected discrete channels above it"),
    paperClaim .dipoleSetup .dipoleSetup .setupPremise
      (journalPages "823-824, section 8"
        "tentative noncentral dipole approximation"),
    paperClaim .dipoleCalculation .dipoleCalculation .intermediate
      (journalPages "823-825, equations (1)-(6)"
        "dipole matrix-element and yield calculation"
        .reconstructedStep),
    paperClaim .dipoleResult .dipoleResult .mainConclusion
      (journalPages "824-825, section 8"
        "induced-transition proportionality, excluded spontaneous coefficient, and elastic failure"),
    paperClaim .evidenceSetup .evidenceSetup .setupPremise
      (journalPages "825-826, section 8"
        "interpret directional dependence as diffraction"),
    paperClaim .evidenceAssessment .evidenceAssessment .evidence
      (journalPages "825-826, section 8"
        "interference evidence supports wave diffraction while exact formula test is deferred"),
    paperClaim .evidenceResult .evidenceResult .mainConclusion
      (journalPages "826, section 8"
        "qualified experimental support without quantitative validation"),
    paperClaim .conservationRestrictedChannelScope
      .conservationRestrictedChannelScope .setupPremise
      (journalPages "804, introduction"
        "energy and momentum conservation restrict possible paths without selecting the individual path"),
    paperClaim .interpretationSetup .interpretationSetup .setupPremise
      (journalPages "803-805, introduction; 826-827, section 9"
        "causally evolving guiding field, particle energy-momentum, and probabilistic paths"),
    paperClaim .interpretationAssessment .interpretationAssessment
      .intermediate
      (journalPages "826-827, section 9"
        "individual outcomes are not fixed by the theory, while hidden phases remain possible but unspecified"),
    paperClaim .interpretationResult .interpretationResult .mainConclusion
      (journalPages "826-827, section 9"
        "practical indeterminism without excluding a deterministic completion"),
    paperClaim .radiationSetup .radiationSetup .setupPremise
      (journalPages "827, section 9"
        "expected light-quantum analogy, decay process, and coupled initial-value problem"),
    paperClaim .radiationOpen .radiationOpen .setupPremise
      (journalPages "827, section 9"
        "coupling, lifetime, transition-probability, damping, and linewidth theories remain open"),
    paperClaim .radiationResult .radiationResult .mainConclusion
      (journalPages "827, section 9"
        "initial-value radiation program remains open after the analogy"),
    paperClaim .completePaperResult .completePaperResult .mainConclusion
      (journalPages "803-827, sections 1-9"
        "complete ordered paper result" .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .stateInterpretationTestScope []
      .interpretationTestScope .introduce .openObligation
      (journalPages "804-805, introduction"
        "retain the partial stationary scope and open decisive nonstationary test"),
    paperStep .statePeriodicSetup [] .periodicSetup .introduce .definition
      (journalPages "805-806, section 1" "state normalized discrete setup"),
    paperStep .supplyPeriodicCalculation []
      .periodicCalculation .computation .deferredCalculation
      (journalPages "805-806, equations (3)-(8)" "calculate discrete weights"),
    paperStep .derivePeriodicResult [.periodicSetup, .periodicCalculation]
      .periodicResult .logicalComposition .paperDerivation
      (journalPages "805-806" "derive discrete state frequencies"),
    paperStep .stateContinuumSetup []
      .continuumSetup .introduce .definition
      (journalPages "806-809, section 2" "pass to aperiodic spectrum"),
    paperStep .supplyContinuumCalculation
      []
      .continuumCalculation .computation .deferredCalculation
      (journalPages "806-809" "calculate continuum coefficient norm-square cell weights"),
    paperStep .deriveContinuumResult
      [.periodicResult, .continuumSetup, .continuumCalculation]
      .continuumResult .logicalComposition .paperDerivation
      (journalPages "808-809" "derive momentum-frequency rule"),
    paperStep .stateOneDimensionalSetup []
      .oneDimensionalSetup .introduce .controlledApproximation
      (journalPages "809-811, section 3" "state short-range channel setup"),
    paperStep .supplyAsymptoticCalculation
      []
      .asymptoticCalculation .computation .deferredCalculation
      (journalPages "809-811" "calculate asymptotic channel amplitudes"),
    paperStep .supplyFluxCalculation
      []
      .fluxCalculation .computation .deferredCalculation
      (journalPages "811-813, section 4" "calculate wave-energy flux"),
    paperStep .deriveOneDimensionalResult
      [.continuumResult, .oneDimensionalSetup,
        .asymptoticCalculation, .fluxCalculation]
      .oneDimensionalResult .logicalComposition .paperDerivation
      (journalPages "812-813" "derive probability balance"),
    paperStep .stateDirectionalSetup []
      .directionalSetup .introduce .definition
      (journalPages "813-816, section 5" "state three-dimensional setup"),
    paperStep .supplyDirectionalCalculation
      []
      .directionalCalculation .computation .deferredCalculation
      (journalPages "815-816" "calculate spherical asymptotic intensity"),
    paperStep .deriveDirectionalFormula
      [.continuumResult, .directionalSetup, .directionalCalculation]
      .directionalFormula .computation .paperDerivation
      (journalPages "816, equation (19)"
        "project the displayed directional-frequency value from the selected spherical calculation"
        .reconstructedStep),
    paperStep .deriveDirectionalResult
      [.continuumResult, .directionalSetup, .directionalCalculation,
        .directionalFormula]
      .directionalResult .logicalComposition .interpretiveInference
      (journalPages "815-816" "interpret intensity as directional frequency"),
    paperStep .stateElasticSetup []
      .elasticSetup .approximation .controlledApproximation
      (journalPages "816-819, section 6" "state elastic Born approximation"),
    paperStep .supplyElasticCalculation
      []
      .elasticCalculation .computation .deferredCalculation
      (journalPages "816-819"
        "calculate elastic amplitude and retain equation (11) weight"),
    paperStep .deriveElasticResult
      [.directionalResult, .elasticSetup, .elasticCalculation]
      .elasticResult .logicalComposition .paperDerivation
      (journalPages "818-819" "derive elastic probability"),
    paperStep .stateInelasticSetup []
      .inelasticSetup .introduce .physicalPrinciple
      (journalPages "819-821, section 7" "state electron-atom channel setup"),
    paperStep .supplyInelasticCalculation
      []
      .inelasticCalculation .computation .deferredCalculation
      (journalPages "820-822" "derive and solve channel equations"),
    paperStep .deriveInelasticFormula
      [.elasticResult, .inelasticSetup, .inelasticCalculation]
      .inelasticFormula .computation .paperDerivation
      (journalPages "822, equations (9)-(10)"
        "project the selected channel energy and transition-probability values"
        .reconstructedStep),
    paperStep .deriveInelasticResult
      [.elasticResult, .inelasticSetup, .inelasticCalculation,
        .inelasticFormula]
      .inelasticResult .logicalComposition .paperDerivation
      (journalPages "821-822" "derive transition probabilities"),
    paperStep .stateThresholdSetup []
      .thresholdSetup .introduce .physicalPrinciple
      (journalPages "822-823, section 8" "order atomic levels"),
    paperStep .stateBelowFirstThreshold []
      .belowFirstThreshold .introduce .physicalPrinciple
      (journalPages "822" "select below-threshold incident energy"),
    paperStep .stateAboveFirstThreshold []
      .aboveFirstThreshold .introduce .physicalPrinciple
      (journalPages "822-823"
        "select incident energy between first and second thresholds"),
    paperStep .supplyThresholdCalculation
      []
      .thresholdCalculation .computation .paperDerivation
      (journalPages "822-823" "classify open channels"),
    paperStep .deriveThresholdResult
      [.inelasticResult, .thresholdSetup,
        .belowFirstThreshold, .aboveFirstThreshold,
        .thresholdCalculation]
      .thresholdResult .logicalComposition .paperDerivation
      (journalPages "822-823" "derive threshold structure"),
    paperStep .stateDipoleSetup []
      .dipoleSetup .approximation .controlledApproximation
      (journalPages "823-824" "state tentative dipole regime"),
    paperStep .supplyDipoleCalculation
      []
      .dipoleCalculation .computation .deferredCalculation
      (journalPages "823-825" "calculate dipole yields"),
    paperStep .deriveDipoleResult
      [.inelasticResult, .dipoleSetup, .dipoleCalculation]
      .dipoleResult .logicalComposition .paperDerivation
      (journalPages "824-825" "derive scoped comparison and failure"),
    paperStep .stateEvidenceSetup []
      .evidenceSetup .introduce .interpretiveInference
      (journalPages "825-826" "identify diffraction pattern"),
    paperStep .supplyEvidenceAssessment []
      .evidenceAssessment .evidentialSupport .interpretiveInference
      (journalPages "825-826" "compare qualitative experiments"),
    paperStep .deriveEvidenceResult
      [.directionalResult, .evidenceSetup, .evidenceAssessment]
      .evidenceResult .logicalComposition .paperDerivation
      (journalPages "826" "retain deferred quantitative test"),
    paperStep .stateConservationRestrictedChannelScope []
      .conservationRestrictedChannelScope .introduce .physicalPrinciple
      (journalPages "804, introduction"
        "retain conservation-restricted but not conservation-selected paths"),
    paperStep .stateInterpretationSetup []
      .interpretationSetup .introduce .physicalPrinciple
      (journalPages "803-805; 826-827" "state guiding-field interpretation"),
    paperStep .supplyInterpretationAssessment
      []
      .interpretationAssessment .logicalComposition .interpretiveInference
      (journalPages "826-827" "assess determination and hidden phases"),
    paperStep .deriveInterpretationResult
      [.inelasticResult, .conservationRestrictedChannelScope,
        .interpretationSetup, .interpretationAssessment]
      .interpretationResult .logicalComposition .paperDerivation
      (journalPages "826-827" "derive practical indeterminism"),
    paperStep .stateRadiationSetup []
      .radiationSetup .introduce .authorExpectation
      (journalPages "827" "expect analogous light-quantum treatment"),
    paperStep .stateRadiationOpen []
      .radiationOpen .introduce .openObligation
      (journalPages "827" "retain unknown coupling and lifetime theory"),
    paperStep .deriveRadiationResult [.radiationSetup, .radiationOpen]
      .radiationResult .logicalComposition .logicalRule
      (journalPages "827" "record open radiation extension"),
    paperStep .assembleCompletePaper
      [.interpretationTestScope, .periodicResult, .continuumResult,
        .oneDimensionalResult,
        .directionalResult, .elasticResult, .inelasticResult,
        .thresholdResult, .dipoleResult, .evidenceResult,
        .interpretationResult, .radiationResult]
      .completePaperResult .logicalComposition .logicalRule
      (journalPages "803-827" "assemble all distinct routes"
        .reconstructedStep)
  ]

def interpretationTestScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interpretationTestScope,
    kind := .openNonstationaryDecisiveTest,
    dependsOn := [],
    steps := [.stateInterpretationTestScope],
    outputs := [.interpretationTestScope] }

def periodicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .periodicFrequencies, kind := .normalizedDiscreteWeights,
    dependsOn := [],
    steps := [.statePeriodicSetup, .supplyPeriodicCalculation,
      .derivePeriodicResult],
    outputs := [.periodicResult] }

def continuumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .continuumFrequencies, kind := .continuumCellLimit,
    dependsOn := [.periodicFrequencies],
    steps := [.stateContinuumSetup, .supplyContinuumCalculation,
      .deriveContinuumResult],
    outputs := [.continuumResult] }

def oneDimensionalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneDimensionalFlux, kind := .asymptoticFluxBalance,
    dependsOn := [.continuumFrequencies],
    steps := [.stateOneDimensionalSetup, .supplyAsymptoticCalculation,
      .supplyFluxCalculation, .deriveOneDimensionalResult],
    outputs := [.oneDimensionalResult] }

def directionalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .directionalScattering, kind := .sphericalDirectionalWeight,
    dependsOn := [.continuumFrequencies],
    steps := [.stateDirectionalSetup, .supplyDirectionalCalculation,
      .deriveDirectionalFormula, .deriveDirectionalResult],
    outputs := [.directionalResult] }

def elasticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .elasticScattering, kind := .elasticBornApproximation,
    dependsOn := [.directionalScattering],
    steps := [.stateElasticSetup, .supplyElasticCalculation,
      .deriveElasticResult],
    outputs := [.elasticResult] }

def inelasticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .inelasticTransition, kind := .inelasticChannelReduction,
    dependsOn := [.elasticScattering],
    steps := [.stateInelasticSetup, .supplyInelasticCalculation,
      .deriveInelasticFormula, .deriveInelasticResult],
    outputs := [.inelasticResult] }

def thresholdRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thresholdStructure, kind := .energyThresholdClassification,
    dependsOn := [.inelasticTransition],
    steps := [.stateThresholdSetup, .stateBelowFirstThreshold,
      .stateAboveFirstThreshold,
      .supplyThresholdCalculation, .deriveThresholdResult],
    outputs := [.thresholdResult] }

def dipoleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dipoleAssessment, kind := .qualifiedDipoleComparison,
    dependsOn := [.inelasticTransition],
    steps := [.stateDipoleSetup, .supplyDipoleCalculation,
      .deriveDipoleResult],
    outputs := [.dipoleResult] }

def evidenceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedEvidence, kind := .diffractionEvidenceAssessment,
    dependsOn := [.directionalScattering],
    steps := [.stateEvidenceSetup, .supplyEvidenceAssessment,
      .deriveEvidenceResult],
    outputs := [.evidenceResult] }

def interpretationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .practicalIndeterminism, kind := .probabilisticInterpretation,
    dependsOn := [.inelasticTransition],
    steps := [.stateConservationRestrictedChannelScope,
      .stateInterpretationSetup, .supplyInterpretationAssessment,
      .deriveInterpretationResult],
    outputs := [.interpretationResult] }

def radiationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .openRadiationExtension, kind := .expectedButOpenExtension,
    dependsOn := [],
    steps := [.stateRadiationSetup, .stateRadiationOpen,
      .deriveRadiationResult],
    outputs := [.radiationResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.interpretationTestScope, .periodicFrequencies,
      .continuumFrequencies,
      .oneDimensionalFlux, .directionalScattering, .elasticScattering,
      .inelasticTransition, .thresholdStructure, .dipoleAssessment,
      .qualifiedEvidence, .practicalIndeterminism, .openRadiationExtension],
    steps := [.assembleCompletePaper],
    outputs := [.completePaperResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [interpretationTestScopeRoute, periodicRoute, continuumRoute,
    oneDimensionalRoute, directionalRoute, elasticRoute, inelasticRoute,
    thresholdRoute, dipoleRoute, evidenceRoute, interpretationRoute,
    radiationRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Born 1926: Quantenmechanik der Stossvorgaenge",
    sources := [journalPages "803-827" "original full paper"],
    claims := claims, steps := rawSteps,
    mainConclusion := .completePaperResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    interpretationTestScopeRoute.dependsOn = [] ∧
      periodicRoute.dependsOn = [] ∧
      continuumRoute.dependsOn = [.periodicFrequencies] ∧
      oneDimensionalRoute.dependsOn = [.continuumFrequencies] ∧
      directionalRoute.dependsOn = [.continuumFrequencies] ∧
      elasticRoute.dependsOn = [.directionalScattering] ∧
      inelasticRoute.dependsOn = [.elasticScattering] ∧
      thresholdRoute.dependsOn = [.inelasticTransition] ∧
      dipoleRoute.dependsOn = [.inelasticTransition] ∧
      evidenceRoute.dependsOn = [.directionalScattering] ∧
      interpretationRoute.dependsOn = [.inelasticTransition] ∧
      radiationRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.interpretationTestScope, .periodicFrequencies,
          .continuumFrequencies,
          .oneDimensionalFlux, .directionalScattering,
          .elasticScattering, .inelasticTransition,
          .thresholdStructure, .dipoleAssessment,
          .qualifiedEvidence, .practicalIndeterminism,
          .openRadiationExtension] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateInterpretationTestScope =
        some ([], .interpretationTestScope) ∧
      argument.stepRule? .statePeriodicSetup =
        some ([], .periodicSetup) ∧
      argument.stepRule? .stateContinuumSetup =
        some ([], .continuumSetup) ∧
      argument.stepRule? .stateOneDimensionalSetup =
        some ([], .oneDimensionalSetup) ∧
      argument.stepRule? .stateDirectionalSetup =
        some ([], .directionalSetup) ∧
      argument.stepRule? .stateElasticSetup =
        some ([], .elasticSetup) ∧
      argument.stepRule? .stateInelasticSetup =
        some ([], .inelasticSetup) ∧
      argument.stepRule? .stateThresholdSetup =
        some ([], .thresholdSetup) ∧
      argument.stepRule? .stateDipoleSetup =
        some ([], .dipoleSetup) := by
  native_decide

theorem late_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateEvidenceSetup =
        some ([], .evidenceSetup) ∧
      argument.stepRule? .stateConservationRestrictedChannelScope =
        some ([], .conservationRestrictedChannelScope) ∧
      argument.stepRule? .stateInterpretationSetup =
        some ([], .interpretationSetup) ∧
      argument.stepRule? .stateRadiationSetup =
        some ([], .radiationSetup) := by
  native_decide

theorem threshold_and_radiation_inputs_are_independent_hypotheses :
    argument.stepRule? .stateBelowFirstThreshold =
        some ([], .belowFirstThreshold) ∧
      argument.stepRule? .stateAboveFirstThreshold =
        some ([], .aboveFirstThreshold) ∧
      argument.stepRule? .stateRadiationOpen =
        some ([], .radiationOpen) := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyPeriodicCalculation =
        some ([], .periodicCalculation) ∧
      argument.stepRule? .supplyContinuumCalculation =
        some ([], .continuumCalculation) ∧
      argument.stepRule? .supplyAsymptoticCalculation =
        some ([], .asymptoticCalculation) ∧
      argument.stepRule? .supplyFluxCalculation =
        some ([], .fluxCalculation) ∧
      argument.stepRule? .supplyDirectionalCalculation =
        some ([], .directionalCalculation) := by
  native_decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyElasticCalculation =
        some ([], .elasticCalculation) ∧
      argument.stepRule? .supplyInelasticCalculation =
        some ([], .inelasticCalculation) ∧
      argument.stepRule? .supplyThresholdCalculation =
        some ([], .thresholdCalculation) ∧
      argument.stepRule? .supplyDipoleCalculation =
        some ([], .dipoleCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyEvidenceAssessment =
        some ([], .evidenceAssessment) ∧
      argument.stepRule? .supplyInterpretationAssessment =
        some ([], .interpretationAssessment) := by
  native_decide

def continuum_and_one_dimensional_steps_name_inherited_outputs : Prop :=
    argument.stepRule? .derivePeriodicResult =
        some ([.periodicSetup, .periodicCalculation],
          .periodicResult) ∧
      argument.stepRule? .deriveContinuumResult =
        some ([.periodicResult, .continuumSetup,
          .continuumCalculation], .continuumResult) ∧
      argument.stepRule? .deriveOneDimensionalResult =
        some ([.continuumResult, .oneDimensionalSetup,
          .asymptoticCalculation, .fluxCalculation],
          .oneDimensionalResult)

def directional_elastic_and_inelastic_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveDirectionalFormula =
        some ([.continuumResult, .directionalSetup,
          .directionalCalculation], .directionalFormula) ∧
      argument.stepRule? .deriveDirectionalResult =
        some ([.continuumResult, .directionalSetup,
          .directionalCalculation, .directionalFormula],
          .directionalResult) ∧
      argument.stepRule? .deriveElasticResult =
        some ([.directionalResult, .elasticSetup,
          .elasticCalculation], .elasticResult) ∧
      argument.stepRule? .deriveInelasticFormula =
        some ([.elasticResult, .inelasticSetup,
          .inelasticCalculation], .inelasticFormula) ∧
      argument.stepRule? .deriveInelasticResult =
        some ([.elasticResult, .inelasticSetup,
          .inelasticCalculation, .inelasticFormula],
          .inelasticResult)

def threshold_dipole_evidence_and_interpretation_steps_name_inherited_outputs :
    Prop :=
  argument.stepRule? .deriveThresholdResult =
        some ([.inelasticResult, .thresholdSetup,
          .belowFirstThreshold, .aboveFirstThreshold,
          .thresholdCalculation], .thresholdResult) ∧
      argument.stepRule? .deriveDipoleResult =
        some ([.inelasticResult, .dipoleSetup,
          .dipoleCalculation], .dipoleResult) ∧
      argument.stepRule? .deriveEvidenceResult =
        some ([.directionalResult, .evidenceSetup,
          .evidenceAssessment], .evidenceResult) ∧
      argument.stepRule? .deriveInterpretationResult =
        some ([.inelasticResult, .conservationRestrictedChannelScope,
          .interpretationSetup,
          .interpretationAssessment], .interpretationResult)

private theorem continuum_and_one_dimensional_steps_name_inherited_outputs_hold :
    continuum_and_one_dimensional_steps_name_inherited_outputs := by
  unfold continuum_and_one_dimensional_steps_name_inherited_outputs
  native_decide

private theorem directional_elastic_and_inelastic_steps_name_inherited_outputs_hold :
    directional_elastic_and_inelastic_steps_name_inherited_outputs := by
  unfold directional_elastic_and_inelastic_steps_name_inherited_outputs
  native_decide

private theorem
    threshold_dipole_evidence_and_interpretation_steps_name_inherited_outputs_hold :
    threshold_dipole_evidence_and_interpretation_steps_name_inherited_outputs := by
  unfold threshold_dipole_evidence_and_interpretation_steps_name_inherited_outputs
  native_decide

theorem dependent_steps_name_inherited_outputs :
    continuum_and_one_dimensional_steps_name_inherited_outputs ∧
      directional_elastic_and_inelastic_steps_name_inherited_outputs ∧
      threshold_dipole_evidence_and_interpretation_steps_name_inherited_outputs := by
  exact
    ⟨continuum_and_one_dimensional_steps_name_inherited_outputs_hold,
      directional_elastic_and_inelastic_steps_name_inherited_outputs_hold,
      threshold_dipole_evidence_and_interpretation_steps_name_inherited_outputs_hold⟩

def continuum_through_inelastic_routes_consume_certified_outputs : Prop :=
    argument.ClaimReliesOnStep
        .continuumResult .derivePeriodicResult ∧
      argument.ClaimReliesOnStep
        .oneDimensionalResult .deriveContinuumResult ∧
      argument.ClaimReliesOnStep
        .directionalFormula .deriveContinuumResult ∧
      argument.ClaimReliesOnStep
        .directionalResult .deriveDirectionalFormula ∧
      argument.ClaimReliesOnStep
        .elasticResult .deriveDirectionalResult ∧
      argument.ClaimReliesOnStep
        .inelasticFormula .deriveElasticResult ∧
      argument.ClaimReliesOnStep
        .inelasticResult .deriveInelasticFormula

def descendant_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .thresholdResult .deriveInelasticResult ∧
      argument.ClaimReliesOnStep
        .dipoleResult .deriveInelasticResult ∧
      argument.ClaimReliesOnStep
        .evidenceResult .deriveDirectionalResult ∧
      argument.ClaimReliesOnStep
        .interpretationResult .deriveInelasticResult

def complete_route_consumes_every_certified_output : Prop :=
  argument.ClaimReliesOnStep
        .completePaperResult .stateInterpretationTestScope ∧
      argument.ClaimReliesOnStep
        .completePaperResult .derivePeriodicResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveContinuumResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveOneDimensionalResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveDirectionalResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveElasticResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveInelasticResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveThresholdResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveDipoleResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveEvidenceResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveInterpretationResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveRadiationResult

private theorem continuum_through_inelastic_routes_consume_certified_outputs_hold :
    continuum_through_inelastic_routes_consume_certified_outputs := by
  unfold continuum_through_inelastic_routes_consume_certified_outputs
  native_decide

private theorem descendant_routes_consume_certified_outputs_hold :
    descendant_routes_consume_certified_outputs := by
  unfold descendant_routes_consume_certified_outputs
  native_decide

private theorem complete_route_consumes_every_certified_output_hold :
    complete_route_consumes_every_certified_output := by
  unfold complete_route_consumes_every_certified_output
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    continuum_through_inelastic_routes_consume_certified_outputs ∧
      descendant_routes_consume_certified_outputs ∧
      complete_route_consumes_every_certified_output := by
  exact
    ⟨continuum_through_inelastic_routes_consume_certified_outputs_hold,
      descendant_routes_consume_certified_outputs_hold,
      complete_route_consumes_every_certified_output_hold⟩

theorem dipole_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .dipoleResult .controlledApproximation := by
  decide

theorem evidence_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .evidenceResult .interpretiveInference := by
  decide

theorem radiation_result_retains_expectation_and_open_obligation :
    argument.ClaimReliesOnJustification .radiationResult .authorExpectation /\
      argument.ClaimReliesOnJustification .radiationResult .openObligation := by
  decide

theorem interpretation_test_scope_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .interpretationTestScope .openObligation := by
  decide

theorem complete_result_retains_interpretation_test_scope :
    argument.ClaimReliesOnStep
      .completePaperResult .stateInterpretationTestScope := by
  decide

end PhysicsLogic.Papers.BornCollisions1926
