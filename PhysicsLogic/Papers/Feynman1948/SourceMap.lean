import PhysicsLogic.Logic.Route

/-!
# Source Map for Feynman 1948

This auxiliary graph records source order and epistemic provenance. It does
not supply the path postulates, calculations, or conclusions as proofs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Feynman1948

open PhysicsLogic.Logic

inductive Atom where
  | alternativeSetup
  | coherentAlternativeCalculation
  | measuredAlternativeCalculation
  | alternativeRuleDistinction
  | alternativeSuperposition
  | pathSetup
  | pathSuperpositionCalculation
  | actionPhasePostulate
  | combinedPathAmplitudeCalculation
  | pathProbabilityInterpretation
  | pathAmplitudePostulates
  | waveFunctionSetup
  | waveFunctionCalculation
  | waveFunctionBridge
  | waveFunctionFactorization
  | schrodingerSetup
  | shortTimeCalculation
  | schrodingerDerivation
  | shortTimeSchrodingerSourceFormula
  | schrodingerEquivalence
  | finiteSmallClassicalSetup
  | finiteSmallStationaryCalculation
  | finiteSmallApproximationBridge
  | finiteSmallClassicalApproximation
  | classicalSetup
  | classicalStationaryCalculation
  | classicalActionBridge
  | classicalLimit
  | classicalExactnessBridge
  | effectiveClassicalRecovery
  | transitionSetup
  | transitionCalculation
  | displacementCalculation
  | transitionDynamics
  | nonlocalSetup
  | nonlocalAssessment
  | nonlocalGeneralization
  | oscillatorSetup
  | oscillatorCalculation
  | electromagneticExtension
  | oscillatorElimination
  | statisticalSetup
  | statisticalDensityMatrixCalculation
  | statisticalDensityMatrix
  | unspecifiedFinalStateCalculation
  | statisticalMechanicsResult
  | formalEquationSetup
  | spinFormalExtensionCalculation
  | relativisticFormalExtensionCalculation
  | formalEquationExtensions
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | alternativeSetup
  | coherentCalculation
  | measuredCalculation
  | ruleDistinction
  | alternativeResult
  | pathSetup
  | pathSuperposition
  | actionPhase
  | combinedPathAmplitude
  | pathInterpretation
  | pathResult
  | waveSetup
  | waveCalculation
  | waveBridge
  | waveResult
  | schrodingerSetup
  | shortTimeCalculation
  | schrodingerDerivation
  | schrodingerSourceFormula
  | schrodingerResult
  | finiteSmallClassicalSetup
  | finiteSmallClassicalCalculation
  | finiteSmallClassicalBridge
  | finiteSmallClassicalResult
  | classicalSetup
  | classicalCalculation
  | classicalBridge
  | classicalResult
  | classicalExactnessBridge
  | effectiveClassicalResult
  | transitionSetup
  | transitionCalculation
  | displacementCalculation
  | transitionResult
  | nonlocalSetup
  | nonlocalAssessment
  | nonlocalResult
  | oscillatorSetup
  | oscillatorCalculation
  | electromagneticExtension
  | oscillatorResult
  | statisticalSetup
  | statisticalDensityMatrixCalculation
  | statisticalDensityMatrix
  | unspecifiedFinalStateCalculation
  | statisticalResult
  | formalEquationSetup
  | spinFormalExtensionCalculation
  | relativisticFormalExtensionCalculation
  | formalEquationResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateAlternativeSetup
  | supplyCoherentCalculation
  | supplyMeasuredCalculation
  | stateRuleDistinction
  | deriveAlternativeResult
  | statePathSetup
  | supplyPathSuperposition
  | stateActionPhasePostulate
  | supplyCombinedPathAmplitude
  | supplyPathInterpretation
  | derivePathResult
  | stateWaveSetup
  | supplyWaveCalculation
  | supplyWaveBridge
  | deriveWaveResult
  | stateSchrodingerSetup
  | supplyShortTimeCalculation
  | supplySchrodingerDerivation
  | retainSchrodingerSourceFormula
  | deriveSchrodingerResult
  | stateFiniteSmallClassicalSetup
  | supplyFiniteSmallClassicalCalculation
  | supplyFiniteSmallClassicalBridge
  | deriveFiniteSmallClassicalResult
  | stateClassicalSetup
  | supplyClassicalCalculation
  | supplyClassicalBridge
  | deriveClassicalResult
  | supplyClassicalExactnessBridge
  | deriveEffectiveClassicalResult
  | stateTransitionSetup
  | supplyTransitionCalculation
  | supplyDisplacementCalculation
  | deriveTransitionResult
  | stateNonlocalSetup
  | supplyNonlocalAssessment
  | deriveNonlocalResult
  | stateOscillatorSetup
  | supplyOscillatorCalculation
  | supplyElectromagneticExtension
  | deriveOscillatorResult
  | stateStatisticalSetup
  | supplyStatisticalDensityMatrixCalculation
  | deriveStatisticalDensityMatrix
  | supplyUnspecifiedFinalStateCalculation
  | deriveStatisticalMechanicsResult
  | stateFormalEquationSetup
  | supplySpinFormalExtensionCalculation
  | supplyRelativisticFormalExtensionCalculation
  | deriveFormalEquationExtensions
  | stateScopeSetup
  | supplyScopeAssessment
  | deriveScopeResult
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | alternativeSuperposition
  | pathAmplitudePostulates
  | waveFunctionFactorization
  | schrodingerEquivalence
  | finiteSmallClassicalApproximation
  | classicalLimit
  | transitionElementDynamics
  | nonlocalActionGeneralization
  | oscillatorElimination
  | statisticalMechanics
  | formalEquationExtensions
  | scopeAssessment
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | measuredVersusUnmeasuredAlternatives
  | idealPathRegionAndActionPhasePostulates
  | additiveActionPastFutureFactorization
  | controlledShortTimeWaveEquation
  | finiteSmallStationaryPhaseApproximation
  | stationaryPhaseClassicalLimit
  | actionVariationOperatorConsequences
  | nonadditiveActionTransitionAmplitude
  | gaussianOscillatorInfluenceFunctional
  | statisticalDensityMatrixAndFinalStateSum
  | formalSpinAndRelativisticEquations
  | explicitLimitations
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. P. Feynman, Space-Time Approach to Non-Relativistic Quantum Mechanics, Reviews of Modern Physics 20 (1948) 367-387"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .alternativeSetup .alternativeSetup .setupPremise
      [originalPaper 368 "three successive complete measurements and a nonempty duplicate-free exhaustive list of intermediate alternatives" .normalizedStatement],
    paperClaim .coherentCalculation .coherentAlternativeCalculation .intermediate
      [originalPaper 369 "equations (3) and (5), segment probabilities are squared moduli and unmeasured complex amplitudes are summed before squaring" .reconstructedStep],
    paperClaim .measuredCalculation .measuredAlternativeCalculation .intermediate
      [originalPaper 369 "equation (4), regime-indexed probability products are summed after an intermediate measurement and its disturbance" .reconstructedStep],
    paperClaim .ruleDistinction .alternativeRuleDistinction .intermediate
      [originalPaper 370
        "retain the paper's distinction between coherent amplitude addition and measured probability addition"
        .normalizedStatement],
    paperClaim .alternativeResult .alternativeSuperposition .mainConclusion
      [originalPaper 370 "distinguish wave-like coherent alternatives from measured particle-like alternatives"],

    paperClaim .pathSetup .pathSetup .setupPremise
      [originalPaper 370 "define a path by configurations at successive times and an ideal path-region measurement" .normalizedStatement],
    paperClaim .pathSuperposition .pathSuperpositionCalculation .intermediate
      [originalPaper 371 "first postulate and equation (9): retain the time-slicing limit of the regional integral over equal-weight path contributions" .reconstructedStep],
    paperClaim .actionPhase .actionPhasePostulate .setupPremise
      [originalPaper 371 "second postulate: retain the explicit equal-normalization exp(i S[path] / hbar) contribution, with phase equal to classical action in units of h"],
    paperClaim .pathInterpretation .pathProbabilityInterpretation .intermediate
      [originalPaper 371 "absolute square of the regional amplitude is the ideal measurement probability" .normalizedStatement],
    paperClaim .combinedPathAmplitude .combinedPathAmplitudeCalculation
      .intermediate
      [originalPaper 372
        "combining the two postulates and using equation (10) gives equation (12), the normalized exponential path integral"
        .reconstructedStep],
    paperClaim .pathResult .pathAmplitudePostulates .mainConclusion
      [originalPaper 372 "retain equations (9)-(12), with equation (11) defining segment action and equation (12) supplied by its separate combination calculation, then package the finite-time path-region amplitude and probability"],

    paperClaim .waveSetup .waveFunctionSetup .setupPremise
      [originalPaper 372 "use local action additivity and split a path region into past and future" .normalizedStatement],
    paperClaim .waveCalculation .waveFunctionCalculation .intermediate
      [originalPaper 373 "factor the exponential and integrations at an intermediate time, equations (13)-(16)" .reconstructedStep],
    paperClaim .waveBridge .waveFunctionBridge .intermediate
      [originalPaper 373 "identify the past factor as the state wave function sufficient for future probabilities" .normalizedStatement],
    paperClaim .waveResult .waveFunctionFactorization .mainConclusion
      [originalPaper 374 "derive the recursive propagation law, equation (18)"],

    paperClaim .schrodingerSetup .schrodingerSetup .setupPremise
      [originalPaper 374 "restrict the equivalence demonstration to Lagrangians quadratic in velocity and short time steps" .normalizedStatement],
    paperClaim .shortTimeCalculation .shortTimeCalculation .intermediate
      [originalPaper 375 "short-time action, oscillatory scaling, normalization, and Taylor expansion calculations" .reconstructedStep],
    paperClaim .schrodingerDerivation .schrodingerDerivation .intermediate
      [originalPaper 376 "derive equation (30) from the controlled first-order expansion" .reconstructedStep],
    paperClaim .schrodingerSourceFormula
      .shortTimeSchrodingerSourceFormula .intermediate
      [originalPaper 374
        "equation (18), first-order one-step recursive action-phase propagation"
        .directStatement,
       originalPaper 375
        "scalar-potential little-o action error, equation-(23) residual, and Gaussian/Taylor formulas, equations (22)-(26)"
        .directStatement,
       originalPaper 376
        "normalization, first-order expansion, and Schroedinger equation, equations (27)-(30)"
        .directStatement],
    paperClaim .schrodingerResult .schrodingerEquivalence .mainConclusion
      [originalPaper 377 "state equivalence in the scoped nonrelativistic cases and retain coordinate-ordering qualifications"],

    paperClaim .finiteSmallClassicalSetup .finiteSmallClassicalSetup
      .setupPremise
      [originalPaper 378
        "for finite very small h, rapidly varying nonstationary phases nearly cancel"
        .normalizedStatement],
    paperClaim .finiteSmallClassicalCalculation
      .finiteSmallStationaryCalculation .intermediate
      [originalPaper 378
        "apply stationary phase before taking the h-to-zero limit"
        .reconstructedStep],
    paperClaim .finiteSmallClassicalBridge
      .finiteSmallApproximationBridge .intermediate
      [originalPaper 378
        "the classical orbit passes approximately through points where the phase varies least rapidly"
        .normalizedStatement],
    paperClaim .finiteSmallClassicalResult
      .finiteSmallClassicalApproximation .mainConclusion
      [originalPaper 378
        "finite-small-h stationary phase selects an approximate classical orbit"
        .normalizedStatement],
    paperClaim .classicalExactnessBridge .classicalExactnessBridge
      .intermediate
      [originalPaper 378
        "for small finite h the classical orbit is selected only approximately, while exact stationarity is obtained in the h-to-zero limit"
        .reconstructedStep],
    paperClaim .effectiveClassicalResult .effectiveClassicalRecovery
      .mainConclusion
      [originalPaper 378
        "the path sum has controlled classical behavior in the small-h regime without exact replacement by one classical path"
        .reconstructedStep],
    paperClaim .classicalSetup .classicalSetup .setupPremise
      [originalPaper 378
        "take h toward zero in the unrestricted intermediate-coordinate integral"
        .normalizedStatement],
    paperClaim .classicalCalculation .classicalStationaryCalculation
      .intermediate
      [originalPaper 378
        "carry stationary phase through the h-to-zero limit"
        .reconstructedStep],
    paperClaim .classicalBridge .classicalActionBridge .intermediate
      [originalPaper 378
        "identify the zero-limit stationary phase with stationarity of the classical action functional"
        .normalizedStatement],
    paperClaim .classicalResult .classicalLimit .mainConclusion
      [originalPaper 379
        "recover Hamilton's principle and the Lagrangian equations of motion"],

    paperClaim .transitionSetup .transitionSetup .setupPremise
      [originalPaper 379 "define transition elements between preparations and later experiments" .normalizedStatement],
    paperClaim .transitionCalculation .transitionCalculation .intermediate
      [originalPaper 380 "vary the action and use integration by parts to establish functional equivalence" .reconstructedStep,
       originalPaper 381 "derive Newton's equation and the coordinate-momentum commutator" .reconstructedStep],
    paperClaim .displacementCalculation .displacementCalculation .intermediate
      [originalPaper 383 "define Hamiltonian and momentum functionals through time and space displacement" .reconstructedStep],
    paperClaim .transitionResult .transitionDynamics .mainConclusion
      [originalPaper 384 "retain integration by parts while relating action variation and displacement functionals to operator dynamics"],

    paperClaim .nonlocalSetup .nonlocalSetup .setupPremise
      [originalPaper 384 "consider actions involving acceleration or coordinates at different times" .normalizedStatement],
    paperClaim .nonlocalAssessment .nonlocalAssessment .intermediate
      [originalPaper 384 "loss of segment additivity and an intermediate wave function, while transition amplitudes remain definable" .normalizedStatement],
    paperClaim .nonlocalResult .nonlocalGeneralization .mainConclusion
      [originalPaper 385 "qualified possible generalization, with details deferred to the thesis"],

    paperClaim .oscillatorSetup .oscillatorSetup .setupPremise
      [originalPaper 385 "particle coupled linearly to a quadratic field oscillator" .normalizedStatement],
    paperClaim .oscillatorCalculation .oscillatorCalculation .intermediate
      [originalPaper 386 "perform the Gaussian oscillator integrations and obtain the forced-oscillator action" .reconstructedStep],
    paperClaim .electromagneticExtension .electromagneticExtension .intermediate
      [originalPaper 386 "indicate extension to elimination of electromagnetic field oscillators"],
    paperClaim .oscillatorResult .oscillatorElimination .mainConclusion
      [originalPaper 386 "retain Gaussian integration, eliminated coordinates, and the particle-history-dependent influence functional"],

    paperClaim .statisticalSetup .statisticalSetup .setupPremise
      [originalPaper 386 "enter the statistical-mechanics discussion after oscillator elimination" .normalizedStatement],
    paperClaim .statisticalDensityMatrixCalculation
      .statisticalDensityMatrixCalculation .intermediate
      [originalPaper 386 "square the transition element, retain separate unprimed and primed history roles, and replace one path history by two histories with phase exp(i(S-S')/h)" .reconstructedStep],
    paperClaim .statisticalDensityMatrix .statisticalDensityMatrix
      .mainConclusion
      [originalPaper 386 "retain the unprimed/primed two-history statistical density-matrix expression"],
    paperClaim .unspecifiedFinalStateCalculation
      .unspecifiedFinalStateCalculation .intermediate
      [originalPaper 386 "sum over final oscillator states when the final state is unspecified" .reconstructedStep],
    paperClaim .statisticalResult .statisticalMechanicsResult
      .mainConclusion
      [originalPaper 386 "use the density-matrix expression for oscillator elimination with unspecified final state"],

    paperClaim .formalEquationSetup .formalEquationSetup .setupPremise
      [originalPaper 386 "consider formal spin inclusion in the path formulation" .normalizedStatement,
       originalPaper 387 "consider formal relativistic path extension" .normalizedStatement],
    paperClaim .spinFormalExtensionCalculation
      .spinFormalExtensionCalculation .intermediate
      [originalPaper 386 "retain the vector-potential and Pauli-replacement roles, replace the interaction term, and make the path coefficient a spin matrix" .reconstructedStep,
       originalPaper 387 "obtain the Pauli spin equation" .reconstructedStep],
    paperClaim .relativisticFormalExtensionCalculation
      .relativisticFormalExtensionCalculation .intermediate
      [originalPaper 387 "add a fourth path coordinate, impose periodic parameter dependence, retain Klein-Gordon and Dirac-modified Lagrangian roles, and obtain the square of the Dirac operator" .reconstructedStep],
    paperClaim .formalEquationResult .formalEquationExtensions
      .mainConclusion
      [originalPaper 387 "retain the Pauli, Klein-Gordon, and squared-Dirac formal equation outputs"],

    paperClaim .scopeSetup .scopeSetup .setupPremise
      [originalPaper 367 "claim mathematical equivalence and no fundamentally new results" .normalizedStatement],
    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [originalPaper 384 "unresolved functional measure, position-measurement limitation, and nonmanifest unitary invariance",
       originalPaper 387 "formal spin and relativistic extensions add no physical understanding"],
    paperClaim .scopeResult .scopeResult .mainConclusion
      [originalPaper 384 "explicit mathematical, position-measurement, and unitary-invariance inadequacies",
       originalPaper 387 "formal-extension and no-new-predictions qualifications"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 367 "paper program and scope",
       originalPaper 371 "path postulates",
       originalPaper 377 "wave-equation equivalence",
       originalPaper 384 "transition elements and limitations",
       originalPaper 386 "oscillator elimination",
       originalPaper 387 "formal equation extensions and closing scope"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateAlternativeSetup, premises := [], conclusion := .alternativeSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyCoherentCalculation, premises := [],
      conclusion := .coherentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyMeasuredCalculation, premises := [],
      conclusion := .measuredCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateRuleDistinction, premises := [],
      conclusion := .ruleDistinction, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveAlternativeResult,
      premises := [.alternativeSetup, .coherentCalculation,
        .measuredCalculation, .ruleDistinction],
      conclusion := .alternativeResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .statePathSetup, premises := [],
      conclusion := .pathSetup, inference := .transport,
      justification := .physicalPrinciple },
    { id := .supplyPathSuperposition,
      premises := [],
      conclusion := .pathSuperposition, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateActionPhasePostulate, premises := [],
      conclusion := .actionPhase, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPathInterpretation,
      premises := [],
      conclusion := .pathInterpretation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyCombinedPathAmplitude, premises := [],
      conclusion := .combinedPathAmplitude, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePathResult,
      premises := [.alternativeResult, .pathSetup, .pathSuperposition,
        .actionPhase, .pathInterpretation,
        .combinedPathAmplitude], conclusion := .pathResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateWaveSetup, premises := [],
      conclusion := .waveSetup, inference := .reduction,
      justification := .definition },
    { id := .supplyWaveCalculation,
      premises := [],
      conclusion := .waveCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyWaveBridge,
      premises := [],
      conclusion := .waveBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveWaveResult,
      premises := [.pathResult, .waveSetup, .waveCalculation, .waveBridge],
      conclusion := .waveResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSchrodingerSetup, premises := [],
      conclusion := .schrodingerSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyShortTimeCalculation,
      premises := [],
      conclusion := .shortTimeCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .supplySchrodingerDerivation,
      premises := [],
      conclusion := .schrodingerDerivation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainSchrodingerSourceFormula,
      premises := [.waveResult, .schrodingerSetup, .shortTimeCalculation,
        .schrodingerDerivation],
      conclusion := .schrodingerSourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSchrodingerResult,
      premises := [.waveResult, .schrodingerSetup, .shortTimeCalculation,
        .schrodingerDerivation], conclusion := .schrodingerResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateFiniteSmallClassicalSetup, premises := [],
      conclusion := .finiteSmallClassicalSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyFiniteSmallClassicalCalculation,
      premises := [],
      conclusion := .finiteSmallClassicalCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyFiniteSmallClassicalBridge,
      premises := [],
      conclusion := .finiteSmallClassicalBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveFiniteSmallClassicalResult,
      premises := [.pathResult, .finiteSmallClassicalSetup,
        .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge],
      conclusion := .finiteSmallClassicalResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyClassicalExactnessBridge,
      premises := [],
      conclusion := .classicalExactnessBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveEffectiveClassicalResult,
      premises := [.finiteSmallClassicalResult, .classicalExactnessBridge],
      conclusion := .effectiveClassicalResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateClassicalSetup, premises := [],
      conclusion := .classicalSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyClassicalCalculation,
      premises := [],
      conclusion := .classicalCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyClassicalBridge,
      premises := [],
      conclusion := .classicalBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveClassicalResult,
      premises := [.pathResult, .classicalSetup, .classicalCalculation,
        .classicalBridge],
      conclusion := .classicalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTransitionSetup, premises := [],
      conclusion := .transitionSetup, inference := .transport,
      justification := .definition },
    { id := .supplyTransitionCalculation,
      premises := [],
      conclusion := .transitionCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .supplyDisplacementCalculation,
      premises := [],
      conclusion := .displacementCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveTransitionResult,
      premises := [.pathResult, .transitionSetup, .transitionCalculation,
        .displacementCalculation], conclusion := .transitionResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateNonlocalSetup, premises := [],
      conclusion := .nonlocalSetup, inference := .transport,
      justification := .physicalPrinciple },
    { id := .supplyNonlocalAssessment,
      premises := [],
      conclusion := .nonlocalAssessment, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveNonlocalResult,
      premises := [.pathResult, .nonlocalSetup, .nonlocalAssessment],
      conclusion := .nonlocalResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .stateOscillatorSetup, premises := [],
      conclusion := .oscillatorSetup, inference := .reduction,
      justification := .physicalPrinciple },
    { id := .supplyOscillatorCalculation,
      premises := [],
      conclusion := .oscillatorCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyElectromagneticExtension,
      premises := [],
      conclusion := .electromagneticExtension,
      inference := .logicalComposition, justification := .deferredCalculation },
    { id := .deriveOscillatorResult,
      premises := [.nonlocalResult, .oscillatorSetup, .oscillatorCalculation,
        .electromagneticExtension], conclusion := .oscillatorResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateStatisticalSetup, premises := [],
      conclusion := .statisticalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStatisticalDensityMatrixCalculation, premises := [],
      conclusion := .statisticalDensityMatrixCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveStatisticalDensityMatrix,
      premises := [.transitionResult, .statisticalSetup,
        .statisticalDensityMatrixCalculation],
      conclusion := .statisticalDensityMatrix,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyUnspecifiedFinalStateCalculation, premises := [],
      conclusion := .unspecifiedFinalStateCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveStatisticalMechanicsResult,
      premises := [.oscillatorResult, .statisticalDensityMatrix,
        .unspecifiedFinalStateCalculation],
      conclusion := .statisticalResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateFormalEquationSetup, premises := [],
      conclusion := .formalEquationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySpinFormalExtensionCalculation, premises := [],
      conclusion := .spinFormalExtensionCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .supplyRelativisticFormalExtensionCalculation, premises := [],
      conclusion := .relativisticFormalExtensionCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveFormalEquationExtensions,
      premises := [.pathResult, .formalEquationSetup,
        .spinFormalExtensionCalculation,
        .relativisticFormalExtensionCalculation],
      conclusion := .formalEquationResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateScopeSetup, premises := [], conclusion := .scopeSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .logicalComposition,
      justification := .openObligation },
    { id := .deriveScopeResult,
      premises := [.scopeSetup, .scopeAssessment], conclusion := .scopeResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .combineCompleteResult,
      premises := [.alternativeResult, .pathResult, .waveResult,
        .schrodingerResult, .finiteSmallClassicalResult, .classicalResult,
        .effectiveClassicalResult, .transitionResult,
        .nonlocalResult, .oscillatorResult, .statisticalResult,
        .formalEquationResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateAlternativeSetup =>
      [originalPaper 368 "nonempty duplicate-free three-measurement alternatives"]
  | .supplyCoherentCalculation =>
      [originalPaper 369 "equations (3) and (5), modulus squares and coherent sum"]
  | .supplyMeasuredCalculation =>
      [originalPaper 369 "equation (4), measured probability-product sum and disturbance"]
  | .stateRuleDistinction =>
      [originalPaper 370 "retain the measured-versus-unmeasured rule distinction"]
  | .deriveAlternativeResult => [originalPaper 370 "wave and particle alternative rules"]
  | .statePathSetup => [originalPaper 370 "time-sliced path and ideal region measurement"]
  | .supplyPathSuperposition => [originalPaper 371 "postulate I and equation (9)"]
  | .stateActionPhasePostulate => [originalPaper 371 "postulate II"]
  | .supplyCombinedPathAmplitude =>
      [originalPaper 372 "combine both postulates and equation (10) into equation (12)"]
  | .supplyPathInterpretation => [originalPaper 371 "regional amplitude probability"]
  | .derivePathResult => [originalPaper 372 "equations (10)-(12) and completion of the path formulation"]
  | .stateWaveSetup => [originalPaper 372 "additive segment action"]
  | .supplyWaveCalculation => [originalPaper 373 "equations (13)-(16)"]
  | .supplyWaveBridge => [originalPaper 373 "past state and future experiment factors"]
  | .deriveWaveResult => [originalPaper 374 "equation (18)"]
  | .stateSchrodingerSetup => [originalPaper 374 "quadratic-velocity scope"]
  | .supplyShortTimeCalculation => [originalPaper 375 "short-time expansion"]
  | .supplySchrodingerDerivation => [originalPaper 376 "equations (27)-(30)"]
  | .retainSchrodingerSourceFormula =>
      [originalPaper 374 "equation (18), first-order recursion",
       originalPaper 375 "equations (22)-(26)",
       originalPaper 376 "equations (27)-(30)"]
  | .deriveSchrodingerResult => [originalPaper 377 "scoped equivalence conclusion"]
  | .stateFiniteSmallClassicalSetup =>
      [originalPaper 378 "finite very small h"]
  | .supplyFiniteSmallClassicalCalculation =>
      [originalPaper 378 "finite-small-h stationary phase"]
  | .supplyFiniteSmallClassicalBridge =>
      [originalPaper 378 "approximate classical orbit selection"]
  | .deriveFiniteSmallClassicalResult =>
      [originalPaper 378 "finite-small-h approximation"]
  | .supplyClassicalExactnessBridge =>
      [originalPaper 378
        "distinguish approximate finite-small-h orbit selection from the exact h-to-zero limit"
        .reconstructedStep]
  | .deriveEffectiveClassicalResult =>
      [originalPaper 378
        "retain controlled classical recovery without exact path-sum replacement"
        .reconstructedStep]
  | .stateClassicalSetup => [originalPaper 378 "h tends to zero"]
  | .supplyClassicalCalculation =>
      [originalPaper 378 "stationary phase in the h-to-zero limit"]
  | .supplyClassicalBridge =>
      [originalPaper 378 "zero-limit stationary action"]
  | .deriveClassicalResult => [originalPaper 379 "Hamilton principle"]
  | .stateTransitionSetup => [originalPaper 379 "transition-element definition"]
  | .supplyTransitionCalculation => [originalPaper 380 "action variation and integration by parts", originalPaper 381 "operator consequences"]
  | .supplyDisplacementCalculation => [originalPaper 383 "time and space displacement functionals"]
  | .deriveTransitionResult => [originalPaper 384 "Hamiltonian and momentum interpretation"]
  | .stateNonlocalSetup => [originalPaper 384 "nonlocal action"]
  | .supplyNonlocalAssessment => [originalPaper 384 "loss of wave function"]
  | .deriveNonlocalResult => [originalPaper 385 "possible generalization"]
  | .stateOscillatorSetup => [originalPaper 385 "quadratic oscillator coupling"]
  | .supplyOscillatorCalculation => [originalPaper 386 "Gaussian integration"]
  | .supplyElectromagneticExtension => [originalPaper 386 "field-oscillator extension"]
  | .deriveOscillatorResult => [originalPaper 386 "influence functional"]
  | .stateStatisticalSetup =>
      [originalPaper 386 "statistical-mechanics application scope"]
  | .supplyStatisticalDensityMatrixCalculation =>
      [originalPaper 386 "square the transition element and introduce two path histories"]
  | .deriveStatisticalDensityMatrix =>
      [originalPaper 386 "retain the exp(i(S-S')/h) density-matrix expression"]
  | .supplyUnspecifiedFinalStateCalculation =>
      [originalPaper 386 "sum over unspecified final oscillator states"]
  | .deriveStatisticalMechanicsResult =>
      [originalPaper 386 "apply the density matrix to oscillator elimination"]
  | .stateFormalEquationSetup =>
      [originalPaper 386 "formal spin and relativistic extension scope"]
  | .supplySpinFormalExtensionCalculation =>
      [originalPaper 386 "spin interaction replacement",
       originalPaper 387 "Pauli spin equation"]
  | .supplyRelativisticFormalExtensionCalculation =>
      [originalPaper 387 "four-coordinate path, Klein-Gordon, and squared Dirac operator"]
  | .deriveFormalEquationExtensions =>
      [originalPaper 387 "retain the formal equation outputs"]
  | .stateScopeSetup => [originalPaper 367 "equivalence and no new results"]
  | .supplyScopeAssessment => [originalPaper 384 "inadequacies", originalPaper 387 "formal extensions"]
  | .deriveScopeResult => [originalPaper 387 "qualified closing scope"]
  | .combineCompleteResult => [originalPaper 367 "paper program", originalPaper 387 "closing scope"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Space-Time Approach to Non-Relativistic Quantum Mechanics (1948)"
    sources := [originalPaper 367 "complete original paper, pp. 367-387"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def alternativeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .alternativeSuperposition,
    kind := .measuredVersusUnmeasuredAlternatives, dependsOn := [],
    steps := [.stateAlternativeSetup, .supplyCoherentCalculation,
      .supplyMeasuredCalculation, .stateRuleDistinction,
      .deriveAlternativeResult],
    outputs := [.alternativeResult] }

def pathRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pathAmplitudePostulates,
    kind := .idealPathRegionAndActionPhasePostulates,
    dependsOn := [.alternativeSuperposition],
    steps := [.statePathSetup, .supplyPathSuperposition,
      .stateActionPhasePostulate, .supplyPathInterpretation,
      .supplyCombinedPathAmplitude,
      .derivePathResult], outputs := [.pathResult] }

def waveRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .waveFunctionFactorization,
    kind := .additiveActionPastFutureFactorization,
    dependsOn := [.pathAmplitudePostulates],
    steps := [.stateWaveSetup, .supplyWaveCalculation,
      .supplyWaveBridge, .deriveWaveResult], outputs := [.waveResult] }

def schrodingerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .schrodingerEquivalence,
    kind := .controlledShortTimeWaveEquation,
    dependsOn := [.waveFunctionFactorization],
    steps := [.stateSchrodingerSetup, .supplyShortTimeCalculation,
      .supplySchrodingerDerivation, .retainSchrodingerSourceFormula,
      .deriveSchrodingerResult],
    outputs := [.schrodingerSourceFormula, .schrodingerResult] }

def finiteSmallClassicalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteSmallClassicalApproximation,
    kind := .finiteSmallStationaryPhaseApproximation,
    dependsOn := [.pathAmplitudePostulates],
    steps := [.stateFiniteSmallClassicalSetup,
      .supplyFiniteSmallClassicalCalculation,
      .supplyFiniteSmallClassicalBridge,
      .deriveFiniteSmallClassicalResult, .supplyClassicalExactnessBridge,
      .deriveEffectiveClassicalResult],
    outputs := [.finiteSmallClassicalResult, .classicalExactnessBridge,
      .effectiveClassicalResult] }

def classicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .classicalLimit, kind := .stationaryPhaseClassicalLimit,
    dependsOn := [.pathAmplitudePostulates],
    steps := [.stateClassicalSetup, .supplyClassicalCalculation,
      .supplyClassicalBridge, .deriveClassicalResult],
    outputs := [.classicalResult] }

def transitionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transitionElementDynamics,
    kind := .actionVariationOperatorConsequences,
    dependsOn := [.pathAmplitudePostulates],
    steps := [.stateTransitionSetup, .supplyTransitionCalculation,
      .supplyDisplacementCalculation, .deriveTransitionResult],
    outputs := [.transitionResult] }

def nonlocalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonlocalActionGeneralization,
    kind := .nonadditiveActionTransitionAmplitude,
    dependsOn := [.pathAmplitudePostulates],
    steps := [.stateNonlocalSetup, .supplyNonlocalAssessment,
      .deriveNonlocalResult], outputs := [.nonlocalResult] }

def oscillatorRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oscillatorElimination,
    kind := .gaussianOscillatorInfluenceFunctional,
    dependsOn := [.nonlocalActionGeneralization],
    steps := [.stateOscillatorSetup, .supplyOscillatorCalculation,
      .supplyElectromagneticExtension, .deriveOscillatorResult],
    outputs := [.oscillatorResult] }

def statisticalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .statisticalMechanics,
    kind := .statisticalDensityMatrixAndFinalStateSum,
    dependsOn := [.transitionElementDynamics, .oscillatorElimination],
    steps := [.stateStatisticalSetup,
      .supplyStatisticalDensityMatrixCalculation,
      .deriveStatisticalDensityMatrix,
      .supplyUnspecifiedFinalStateCalculation,
      .deriveStatisticalMechanicsResult],
    outputs := [.statisticalDensityMatrix, .statisticalResult] }

def formalEquationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .formalEquationExtensions,
    kind := .formalSpinAndRelativisticEquations,
    dependsOn := [.pathAmplitudePostulates],
    steps := [.stateFormalEquationSetup,
      .supplySpinFormalExtensionCalculation,
      .supplyRelativisticFormalExtensionCalculation,
      .deriveFormalEquationExtensions],
    outputs := [.formalEquationResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAssessment, kind := .explicitLimitations, dependsOn := [],
    steps := [.stateScopeSetup, .supplyScopeAssessment, .deriveScopeResult],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.alternativeSuperposition, .pathAmplitudePostulates,
      .waveFunctionFactorization, .schrodingerEquivalence,
      .finiteSmallClassicalApproximation, .classicalLimit,
      .transitionElementDynamics, .nonlocalActionGeneralization,
      .oscillatorElimination, .statisticalMechanics,
      .formalEquationExtensions, .scopeAssessment],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [alternativeRoute, pathRoute, waveRoute, schrodingerRoute,
    finiteSmallClassicalRoute, classicalRoute, transitionRoute,
    nonlocalRoute, oscillatorRoute, statisticalRoute,
    formalEquationRoute, scopeRoute, completeRoute]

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
    alternativeRoute.dependsOn = [] ∧
      pathRoute.dependsOn = [.alternativeSuperposition] ∧
      waveRoute.dependsOn = [.pathAmplitudePostulates] ∧
      schrodingerRoute.dependsOn = [.waveFunctionFactorization] ∧
      finiteSmallClassicalRoute.dependsOn = [.pathAmplitudePostulates] ∧
      classicalRoute.dependsOn = [.pathAmplitudePostulates] ∧
      transitionRoute.dependsOn = [.pathAmplitudePostulates] ∧
      nonlocalRoute.dependsOn = [.pathAmplitudePostulates] ∧
      oscillatorRoute.dependsOn = [.nonlocalActionGeneralization] ∧
      statisticalRoute.dependsOn =
        [.transitionElementDynamics, .oscillatorElimination] ∧
      formalEquationRoute.dependsOn = [.pathAmplitudePostulates] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.alternativeSuperposition, .pathAmplitudePostulates,
          .waveFunctionFactorization, .schrodingerEquivalence,
          .finiteSmallClassicalApproximation, .classicalLimit,
          .transitionElementDynamics, .nonlocalActionGeneralization,
          .oscillatorElimination, .statisticalMechanics,
          .formalEquationExtensions, .scopeAssessment] := by
  native_decide

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .statePathSetup =
        some ([], .pathSetup) ∧
      argument.stepRule? .stateWaveSetup =
        some ([], .waveSetup) ∧
      argument.stepRule? .stateSchrodingerSetup =
        some ([], .schrodingerSetup) ∧
      argument.stepRule? .stateFiniteSmallClassicalSetup =
        some ([], .finiteSmallClassicalSetup) ∧
      argument.stepRule? .stateClassicalSetup =
        some ([], .classicalSetup) ∧
      argument.stepRule? .stateTransitionSetup =
        some ([], .transitionSetup) ∧
      argument.stepRule? .stateNonlocalSetup =
        some ([], .nonlocalSetup) ∧
      argument.stepRule? .stateOscillatorSetup =
        some ([], .oscillatorSetup) ∧
      argument.stepRule? .stateStatisticalSetup =
        some ([], .statisticalSetup) ∧
      argument.stepRule? .stateFormalEquationSetup =
        some ([], .formalEquationSetup) := by
  native_decide

theorem alternative_path_and_wave_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyCoherentCalculation =
        some ([], .coherentCalculation) ∧
      argument.stepRule? .supplyMeasuredCalculation =
        some ([], .measuredCalculation) ∧
      argument.stepRule? .stateRuleDistinction =
        some ([], .ruleDistinction) ∧
      argument.stepRule? .supplyPathSuperposition =
        some ([], .pathSuperposition) ∧
      argument.stepRule? .stateActionPhasePostulate =
        some ([], .actionPhase) ∧
      argument.stepRule? .supplyPathInterpretation =
        some ([], .pathInterpretation) ∧
      argument.stepRule? .supplyCombinedPathAmplitude =
        some ([], .combinedPathAmplitude) ∧
      argument.stepRule? .supplyWaveCalculation =
        some ([], .waveCalculation) ∧
      argument.stepRule? .supplyWaveBridge =
        some ([], .waveBridge) := by
  native_decide

theorem schrodinger_and_classical_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyShortTimeCalculation =
        some ([], .shortTimeCalculation) ∧
      argument.stepRule? .supplySchrodingerDerivation =
        some ([], .schrodingerDerivation) ∧
      argument.stepRule? .supplyFiniteSmallClassicalCalculation =
        some ([], .finiteSmallClassicalCalculation) ∧
      argument.stepRule? .supplyFiniteSmallClassicalBridge =
        some ([], .finiteSmallClassicalBridge) ∧
      argument.stepRule? .supplyClassicalExactnessBridge =
        some ([], .classicalExactnessBridge) ∧
      argument.stepRule? .supplyClassicalCalculation =
        some ([], .classicalCalculation) ∧
      argument.stepRule? .supplyClassicalBridge =
        some ([], .classicalBridge) := by
  native_decide

theorem transition_nonlocal_oscillator_statistical_and_scope_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyTransitionCalculation =
        some ([], .transitionCalculation) ∧
      argument.stepRule? .supplyDisplacementCalculation =
        some ([], .displacementCalculation) ∧
      argument.stepRule? .supplyNonlocalAssessment =
        some ([], .nonlocalAssessment) ∧
      argument.stepRule? .supplyOscillatorCalculation =
        some ([], .oscillatorCalculation) ∧
      argument.stepRule? .supplyElectromagneticExtension =
        some ([], .electromagneticExtension) ∧
      argument.stepRule? .supplyStatisticalDensityMatrixCalculation =
        some ([], .statisticalDensityMatrixCalculation) ∧
      argument.stepRule? .supplyUnspecifiedFinalStateCalculation =
        some ([], .unspecifiedFinalStateCalculation) ∧
      argument.stepRule? .supplyScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem formal_equation_extension_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySpinFormalExtensionCalculation =
        some ([], .spinFormalExtensionCalculation) ∧
      argument.stepRule? .supplyRelativisticFormalExtensionCalculation =
        some ([], .relativisticFormalExtensionCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveAlternativeResult =
        some
          ([.alternativeSetup, .coherentCalculation,
            .measuredCalculation, .ruleDistinction],
            .alternativeResult) ∧
      argument.stepRule? .derivePathResult =
        some
          ([.alternativeResult, .pathSetup, .pathSuperposition,
            .actionPhase, .pathInterpretation, .combinedPathAmplitude],
            .pathResult) ∧
      argument.stepRule? .deriveWaveResult =
        some
          ([.pathResult, .waveSetup, .waveCalculation, .waveBridge],
            .waveResult) ∧
      argument.stepRule? .deriveSchrodingerResult =
        some
          ([.waveResult, .schrodingerSetup, .shortTimeCalculation,
            .schrodingerDerivation],
            .schrodingerResult) ∧
      argument.stepRule? .retainSchrodingerSourceFormula =
        some
          ([.waveResult, .schrodingerSetup, .shortTimeCalculation,
            .schrodingerDerivation],
            .schrodingerSourceFormula) ∧
      argument.stepRule? .deriveFiniteSmallClassicalResult =
        some
          ([.pathResult, .finiteSmallClassicalSetup,
            .finiteSmallClassicalCalculation,
            .finiteSmallClassicalBridge],
            .finiteSmallClassicalResult) ∧
      argument.stepRule? .deriveEffectiveClassicalResult =
        some
          ([.finiteSmallClassicalResult, .classicalExactnessBridge],
            .effectiveClassicalResult) ∧
      argument.stepRule? .deriveClassicalResult =
        some
          ([.pathResult, .classicalSetup, .classicalCalculation,
            .classicalBridge],
            .classicalResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveTransitionResult =
        some
          ([.pathResult, .transitionSetup, .transitionCalculation,
            .displacementCalculation],
            .transitionResult) ∧
      argument.stepRule? .deriveNonlocalResult =
        some
          ([.pathResult, .nonlocalSetup, .nonlocalAssessment],
            .nonlocalResult) ∧
      argument.stepRule? .deriveOscillatorResult =
        some
          ([.nonlocalResult, .oscillatorSetup, .oscillatorCalculation,
            .electromagneticExtension],
            .oscillatorResult) ∧
      argument.stepRule? .deriveStatisticalDensityMatrix =
        some
          ([.transitionResult, .statisticalSetup,
            .statisticalDensityMatrixCalculation],
            .statisticalDensityMatrix) ∧
      argument.stepRule? .deriveStatisticalMechanicsResult =
        some
          ([.oscillatorResult, .statisticalDensityMatrix,
            .unspecifiedFinalStateCalculation],
            .statisticalResult) ∧
      argument.stepRule? .deriveFormalEquationExtensions =
        some
          ([.pathResult, .formalEquationSetup,
            .spinFormalExtensionCalculation,
            .relativisticFormalExtensionCalculation],
            .formalEquationResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.scopeSetup, .scopeAssessment], .scopeResult) ∧
      argument.stepRule? .combineCompleteResult =
        some
          ([.alternativeResult, .pathResult, .waveResult,
            .schrodingerResult, .finiteSmallClassicalResult,
            .classicalResult, .effectiveClassicalResult,
            .transitionResult, .nonlocalResult, .oscillatorResult,
            .statisticalResult, .formalEquationResult, .scopeResult],
            .completeResult) := by
  native_decide

theorem statistical_density_matrix_and_final_state_sum_remain_separate :
    argument.stepRule? .deriveStatisticalDensityMatrix =
        some
          ([.transitionResult, .statisticalSetup,
            .statisticalDensityMatrixCalculation],
            .statisticalDensityMatrix) ∧
      argument.stepRule? .deriveStatisticalMechanicsResult =
        some
          ([.oscillatorResult, .statisticalDensityMatrix,
            .unspecifiedFinalStateCalculation],
            .statisticalResult) ∧
      argument.ClaimIndependentOfStep
        .statisticalDensityMatrix .deriveOscillatorResult ∧
      argument.ClaimReliesOnStep
        .statisticalResult .deriveStatisticalDensityMatrix := by
  native_decide

theorem formal_spin_and_relativistic_equations_remain_separate :
    argument.stepRule? .deriveFormalEquationExtensions =
        some
          ([.pathResult, .formalEquationSetup,
            .spinFormalExtensionCalculation,
            .relativisticFormalExtensionCalculation],
            .formalEquationResult) ∧
      argument.ClaimReliesOnStep
        .formalEquationResult .supplySpinFormalExtensionCalculation ∧
      argument.ClaimReliesOnStep
        .formalEquationResult
          .supplyRelativisticFormalExtensionCalculation := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .pathResult .deriveAlternativeResult ∧
      argument.ClaimReliesOnStep
        .waveResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .schrodingerResult .deriveWaveResult ∧
      argument.ClaimReliesOnStep
        .finiteSmallClassicalResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .effectiveClassicalResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .classicalResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .transitionResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .nonlocalResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .oscillatorResult .deriveNonlocalResult ∧
      argument.ClaimReliesOnStep
        .statisticalDensityMatrix .deriveTransitionResult ∧
      argument.ClaimReliesOnStep
        .statisticalResult .deriveOscillatorResult ∧
      argument.ClaimReliesOnStep
        .statisticalResult .deriveStatisticalDensityMatrix ∧
      argument.ClaimReliesOnStep
        .formalEquationResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveAlternativeResult ∧
      argument.ClaimReliesOnStep
        .completeResult .derivePathResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveWaveResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSchrodingerResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFiniteSmallClassicalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveClassicalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveEffectiveClassicalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveTransitionResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveNonlocalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveOscillatorResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveStatisticalMechanicsResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFormalEquationExtensions ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveScopeResult := by
  native_decide

/--
Feynman's finite-small-h statement is an approximation route.  It does not
quietly become the distinct h-to-zero premise used for Hamilton's principle,
and the exact-limit route does not borrow the finite-small conclusion.
-/
theorem finite_small_approximation_and_zero_limit_remain_distinct :
    argument.stepRule? .deriveEffectiveClassicalResult =
        some ([.finiteSmallClassicalResult, .classicalExactnessBridge],
          .effectiveClassicalResult) ∧
      argument.stepRule? .deriveClassicalResult =
        some ([.pathResult, .classicalSetup, .classicalCalculation,
          .classicalBridge], .classicalResult) ∧
      argument.ClaimIndependentOfStep
        .effectiveClassicalResult .stateClassicalSetup ∧
      argument.ClaimIndependentOfStep
        .classicalResult .deriveFiniteSmallClassicalResult := by
  native_decide

theorem path_result_retains_physical_postulates_and_deferred_sum :
    argument.ClaimReliesOnJustification .pathResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .pathResult .deferredCalculation := by
  decide

theorem schrodinger_result_retains_controlled_short_time_approximation :
    argument.ClaimReliesOnStep
        .schrodingerSourceFormula .supplySchrodingerDerivation ∧
      argument.ClaimReliesOnJustification
        .schrodingerResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .schrodingerResult .deferredCalculation := by
  decide

theorem schrodinger_route_exposes_source_formula :
    schrodingerRoute.outputs.contains .schrodingerSourceFormula = true ∧
      argument.stepRule? .retainSchrodingerSourceFormula =
        some
          ([.waveResult, .schrodingerSetup, .shortTimeCalculation,
            .schrodingerDerivation],
            .schrodingerSourceFormula) := by
  native_decide

theorem effective_classical_recovery_retains_approximate_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .effectiveClassicalResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .effectiveClassicalResult .interpretiveInference := by
  decide

theorem nonlocal_generalization_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .nonlocalResult .authorExpectation := by
  decide

theorem scope_result_retains_open_obligations :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

theorem complete_result_retains_physical_approximate_expected_and_open_inputs :
    argument.ClaimReliesOnJustification
        .completeResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
          .completeResult .controlledApproximation ∧
        argument.ClaimReliesOnJustification
            .completeResult .authorExpectation ∧
          argument.ClaimReliesOnJustification
            .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Feynman1948
