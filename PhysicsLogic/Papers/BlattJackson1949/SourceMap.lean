import PhysicsLogic.Logic.Route

/-!
# Blatt-Jackson 1949 Source Map

This module records claim provenance and route order in the original paper.
The semantic formalization remains in
`PhysicsLogic.Papers.BlattJackson1949`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BlattJackson1949

open PhysicsLogic.Logic

inductive Atom where
  | variationalSetup
  | schwingerVariationalCalculation
  | establishedVariationalFoundation
  | zeroEnergyTrialPhysicalSetup
  | zeroEnergyTrialSetup
  | zeroEnergyInteriorControl
  | effectiveRangeReductionCalculation
  | effectiveRangeIdentificationBridge
  | establishedShapeIndependentLaw
  | intrinsicRangeCalculation
  | intrinsicRangeInterpretation
  | establishedIntrinsicRangeScope
  | selectedReductionAndAutonomousEmergence
  | boundStateContinuationCalculation
  | establishedBoundStateRelation
  | boundStateFormulaPackage
  | tripletExtractionSetup
  | tripletExtractionCalculation
  | establishedTripletExtraction
  | singletRangeAssessment
  | qualifiedSingletRangeResult
  | higherOrderShapeCalculation
  | shapeCoefficientInterpretation
  | establishedHigherOrderShapeScope
  | higherOrderDeuteronCalculation
  | higherOrderDeuteronInterpretation
  | establishedHigherOrderDeuteronAssessment
  | sharedEffectiveRangeReduction
  | paperScopeQualifications
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | variationalSetup
  | variationalCalculation
  | variationalResult
  | effectivePhysicalSetup
  | effectiveSetup
  | zeroEnergyControl
  | effectiveCalculation
  | effectiveIdentification
  | effectiveResult
  | intrinsicCalculation
  | intrinsicInterpretation
  | intrinsicResult
  | reductionEmergenceResult
  | boundCalculation
  | boundResult
  | boundFormula
  | tripletSetup
  | tripletCalculation
  | tripletResult
  | singletAssessment
  | singletResult
  | higherCalculation
  | higherInterpretation
  | higherResult
  | higherDeuteronCalculation
  | higherDeuteronInterpretation
  | higherDeuteronResult
  | sharedReduction
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateVariationalSetup
  | supplyVariationalCalculation
  | deriveVariationalResult
  | stateEffectivePhysicalSetup
  | stateEffectiveSetup
  | supplyZeroEnergyControl
  | supplyEffectiveCalculation
  | stateEffectiveIdentificationBridge
  | deriveEffectiveResult
  | supplyIntrinsicCalculation
  | stateIntrinsicInterpretation
  | deriveIntrinsicResult
  | deriveReductionEmergenceResult
  | supplyBoundCalculation
  | deriveBoundResult
  | retainBoundStateFormulaPackage
  | stateTripletSetup
  | supplyTripletCalculation
  | deriveTripletResult
  | stateSingletAssessment
  | deriveSingletResult
  | supplyHigherCalculation
  | stateHigherInterpretation
  | deriveHigherResult
  | supplyHigherDeuteronCalculation
  | stateHigherDeuteronInterpretation
  | deriveHigherDeuteronResult
  | realizeSharedReduction
  | retainPaperScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | variationalFoundation
  | effectiveRangeReduction
  | intrinsicRangeScope
  | boundStateContinuation
  | tripletExtraction
  | singletAssessment
  | higherOrderShape
  | higherOrderDeuteronAssessment
  | sharedEffectiveRange
  | paperScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | stationaryScatteringFunctional
  | controlledZeroEnergyReduction
  | lowEnergyShapeUnderdetermination
  | analyticBoundStateContinuation
  | empiricalTripletParameterExtraction
  | qualifiedSingletDataAssessment
  | higherOrderShapeSensitivity
  | higherOrderBoundStateParameterExtraction
  | sharedTechnicalRealization
  | deferredPaperScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. M. Blatt and J. D. Jackson, On the Interpretation of Neutron-Proton Scattering Data by the Schwinger Variational Method, Physical Review 76, 18-37 (1949)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal p. " ++ toString page) description relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal pp. " ++ pages) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .variationalSetup .variationalSetup .setupPremise
      [pageRange "20-21"
        "short-range neutral S-wave radial and integral-equation setup, equations (2.1)-(2.10)"],
    paperClaim .variationalCalculation .schwingerVariationalCalculation
      .intermediate
      [pageRange "20-22"
        "standing-wave integral equation, symmetric potential and Green contractions, and phase readout underlying equation (2.11)"
        .reconstructedStep],
    paperClaim .variationalResult .establishedVariationalFoundation
      .mainConclusion
      [pageRange "21-22"
        "equation (2.11) is stationary, homogeneous in the trial wave, and quadratically accurate; stationarity alone gives no general bound direction"],

    paperClaim .effectivePhysicalSetup .zeroEnergyTrialPhysicalSetup
      .setupPremise
      [journalPage 22
        "choose the regular integral realization of the zero-energy equation, allowing potential steps, with exterior normalization 1 minus alpha r, equations (3.1)-(3.2)"
        .reconstructedStep],
    paperClaim .effectiveSetup .zeroEnergyTrialSetup .setupPremise
      [pageRange "21-23"
        "combine the established stationary variational foundation with the local zero-energy trial-wave premises"],
    paperClaim .zeroEnergyControl .zeroEnergyInteriorControl .intermediate
      [pageRange "21-23"
        "match the homogeneous wave normalization, control interaction-region error at order k squared, and retain uniform denominator and quadratic-form estimates"
        .reconstructedStep],
    paperClaim .effectiveCalculation .effectiveRangeReductionCalculation
      .intermediate
      [pageRange "22-24"
        "expand the zero-energy trial functional and calculate the effective-range integral, equations (3.6)-(3.9); transfer to the exact phase is checked separately"
        .reconstructedStep],
    paperClaim .effectiveIdentification .effectiveRangeIdentificationBridge
      .intermediate
      [pageRange "19, 21-24"
        "identify the retained two-parameter law plus order-k-four remainder with the controlled phase-function match"
        .reconstructedStep],
    paperClaim .effectiveResult .establishedShapeIndependentLaw
      .mainConclusion
      [pageRange "19, 21-24"
        "shape-independent law k cot delta = -1/a + r0 k squared / 2 with remainder beginning at k to the fourth"],

    paperClaim .intrinsicCalculation .intrinsicRangeCalculation .intermediate
      [pageRange "23-26"
        "define intrinsic range by the zero-energy resonance wave and compare conventional well shapes"
        .reconstructedStep],
    paperClaim .intrinsicInterpretation .intrinsicRangeInterpretation
      .intermediate
      [pageRange "19-20, 25-26"
        "different well shapes can share the measured low-energy parameters"],
    paperClaim .intrinsicResult .establishedIntrinsicRangeScope
      .mainConclusion
      [journalPage 19
        "wells with the same retained coefficients are equivalent low-energy fits although higher coefficients may differ",
       pageRange "25-26"
        "the displayed well shapes give the same shape-independent scattering result while effective range does not determine intrinsic range or well shape"],
    paperClaim .reductionEmergenceResult
      .selectedReductionAndAutonomousEmergence .mainConclusion
      [journalPage 19
        "distinct wells with the same retained coefficients realize one selected low-energy description while higher coefficients may differ"
          .reconstructedStep,
       pageRange "25-26"
        "square and Yukawa wells retain distinct shapes and unresolved intrinsic ranges despite their common shape-independent scattering behavior"
          .reconstructedStep],

    paperClaim .boundCalculation .boundStateContinuationCalculation
      .intermediate
      [pageRange "26-27"
        "retain a nonzero regular decaying radial wave and identify its growing coefficient with equation (5.1); the guarded cotangent representation, continued quartic phase remainder, small-range branch, and selected relative-error budget are raw inputs, not either finished binding formula"
        .reconstructedStep],
    paperClaim .boundResult .establishedBoundStateRelation .mainConclusion
      [journalPage 27
        "derive the S zero, cotangent value, controlled equation (5.3), and equation (5.5)'s computed remainder from the raw readout; retain the quantitative forward and inverse error information"
        .reconstructedStep],
    paperClaim .boundFormula .boundStateFormulaPackage .intermediate
      [pageRange "26-27"
        "retain the printed pole, cotangent, approximate quadratic, zero-range, and iterated formulas; the bound on the computed equation-(5.5) remainder uses a common shape coefficient and a sufficient perturbative branch, not an assumed expansion"
        .reconstructedStep],

    paperClaim .tripletSetup .tripletExtractionSetup .setupPremise
      [pageRange "28-30"
        "epithermal cross section, coherent amplitude, and deuteron binding inputs"],
    paperClaim .tripletCalculation .tripletExtractionCalculation
      .intermediate
      [pageRange "28-30"
        "reduce the central spin-weighted rate and coherent amplitude on the physical sign branch; retain central-parameter calibration, range rounding, and independent experimental qualification"
        .reconstructedStep],
    paperClaim .tripletResult .establishedTripletExtraction
      .mainConclusion
      [journalPage 29
        "preferred triplet effective range 1.56 plus or minus 0.13 times 10^-13 cm; the checked central-value reduction does not derive this experimental uncertainty"],

    paperClaim .singletAssessment .singletRangeAssessment .evidence
      [pageRange "28-31"
        "present fast-neutron data, possible systematic error, and sensitivity to the triplet range"],
    paperClaim .singletResult .qualifiedSingletRangeResult
      .mainConclusion
      [pageRange "30-31"
        "the singlet range is not accurately determined, although improved measurements could determine it"],

    paperClaim .higherCalculation .higherOrderShapeCalculation
      .intermediate
      [pageRange "31-35"
        "iterate the wavefunction, calculate T, and compare square, Gaussian, exponential, and Yukawa wells"
        .reconstructedStep],
    paperClaim .higherInterpretation .shapeCoefficientInterpretation
      .intermediate
      [pageRange "33-36"
        "T is the first shape-sensitive term, is too small for present data, grows with long tails, and may change with tensor forces"],
    paperClaim .higherResult .establishedHigherOrderShapeScope
      .mainConclusion
      [pageRange "34-36"
        "ordinary central wells support the approximation but do not establish shape or the tensor-force correction"],

    paperClaim .higherDeuteronCalculation .higherOrderDeuteronCalculation
      .intermediate
      [pageRange "34-37"
        "insert the shape term into the deuteron pole relation, extract intrinsic range and well depth conditionally for each well shape, evaluate the three literal Table V relations at the same selected physical parameters with explicit domain and accuracy inputs, and retain exact solvability of the square and exponential cases; the printed intervals are not global accuracy certificates"
        .reconstructedStep],
    paperClaim .higherDeuteronInterpretation
      .higherOrderDeuteronInterpretation .intermediate
      [pageRange "35-36"
        "the shape-conditioned parameter plots and formulas do not select one potential shape from the triplet data"],
    paperClaim .higherDeuteronResult
      .establishedHigherOrderDeuteronAssessment .mainConclusion
      [pageRange "34-37"
        "the higher-order deuteron analysis supplies conditional well parameters and interpolation formulas without a unique potential-shape determination"],

    paperClaim .sharedReduction .sharedEffectiveRangeReduction
      .mainConclusion
      [pageRange "21-24, 31-35"
        "zero-energy control, two-parameter phase law, and higher-order smallness realize the reusable low-energy reduction"
        .reconstructedStep],
    paperClaim .scope .paperScopeQualifications .intermediate
      [pageRange "20, 36"
        "proton-proton companion paper and tensor-force treatment are deferred"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble the variational, reduction, shape, bound-state, empirical, and scope routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateVariationalSetup, premises := [],
      conclusion := .variationalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyVariationalCalculation, premises := [],
      conclusion := .variationalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVariationalResult,
      premises := [.variationalSetup, .variationalCalculation],
      conclusion := .variationalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEffectivePhysicalSetup, premises := [],
      conclusion := .effectivePhysicalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateEffectiveSetup,
      premises := [.variationalResult, .effectivePhysicalSetup],
      conclusion := .effectiveSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyZeroEnergyControl, premises := [],
      conclusion := .zeroEnergyControl, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyEffectiveCalculation, premises := [],
      conclusion := .effectiveCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .stateEffectiveIdentificationBridge, premises := [],
      conclusion := .effectiveIdentification,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveEffectiveResult,
      premises := [.effectiveSetup, .zeroEnergyControl,
        .effectiveCalculation, .effectiveIdentification],
      conclusion := .effectiveResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .supplyIntrinsicCalculation, premises := [],
      conclusion := .intrinsicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateIntrinsicInterpretation, premises := [],
      conclusion := .intrinsicInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveIntrinsicResult,
      premises := [.effectiveResult, .intrinsicCalculation,
        .intrinsicInterpretation],
      conclusion := .intrinsicResult, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveReductionEmergenceResult,
      premises := [.intrinsicResult],
      conclusion := .reductionEmergenceResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyBoundCalculation, premises := [],
      conclusion := .boundCalculation, inference := .deformation,
      justification := .controlledApproximation },
    { id := .deriveBoundResult,
      premises := [.effectiveResult, .boundCalculation],
      conclusion := .boundResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .retainBoundStateFormulaPackage,
      premises := [.boundResult], conclusion := .boundFormula,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateTripletSetup, premises := [],
      conclusion := .tripletSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplyTripletCalculation, premises := [],
      conclusion := .tripletCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTripletResult,
      premises := [.tripletSetup, .boundResult, .tripletCalculation],
      conclusion := .tripletResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateSingletAssessment, premises := [],
      conclusion := .singletAssessment, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .deriveSingletResult, premises := [.singletAssessment],
      conclusion := .singletResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyHigherCalculation, premises := [],
      conclusion := .higherCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateHigherInterpretation, premises := [],
      conclusion := .higherInterpretation,
      inference := .logicalComposition,
      justification := .openObligation },
    { id := .deriveHigherResult,
      premises := [.effectiveResult, .higherCalculation,
        .higherInterpretation],
      conclusion := .higherResult, inference := .logicalComposition,
      justification := .openObligation },

    { id := .supplyHigherDeuteronCalculation, premises := [],
      conclusion := .higherDeuteronCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateHigherDeuteronInterpretation, premises := [],
      conclusion := .higherDeuteronInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveHigherDeuteronResult,
      premises := [.tripletResult, .higherResult, .intrinsicResult,
        .higherDeuteronCalculation, .higherDeuteronInterpretation],
      conclusion := .higherDeuteronResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .realizeSharedReduction,
      premises := [.effectiveResult, .higherResult],
      conclusion := .sharedReduction, inference := .transport,
      justification := .logicalRule },
    { id := .retainPaperScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .deferredCalculation },
    { id := .assembleCompleteResult,
      premises := [.variationalResult, .effectiveResult, .intrinsicResult,
        .reductionEmergenceResult, .boundResult, .tripletResult,
        .singletAssessment, .higherResult, .higherDeuteronResult, .scope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateVariationalSetup =>
      [pageRange "20-21" "state the radial and integral-equation setup"]
  | .supplyVariationalCalculation =>
      [pageRange "20-22" "realize the standing-wave integral equation and the numerator and overlap of equation (2.11)"
        .reconstructedStep]
  | .deriveVariationalResult =>
      [pageRange "21-22" "derive stationarity and the quadratic error identity; retain the absence of a general bound guarantee"
        .reconstructedStep]
  | .stateEffectivePhysicalSetup =>
      [journalPage 22
        "state the low-energy and zero-energy trial-wave premises"]
  | .stateEffectiveSetup =>
      [pageRange "21-22"
        "combine the stationary variational result with the zero-energy trial wave"]
  | .supplyZeroEnergyControl =>
      [pageRange "21-23" "control normalized interaction error through order k squared with explicit uniform estimates"
        .reconstructedStep]
  | .supplyEffectiveCalculation =>
      [pageRange "22-24" "supply the trial-functional expansion and the integral in equations (3.8)-(3.9)"
        .reconstructedStep]
  | .stateEffectiveIdentificationBridge =>
      [pageRange "19, 21-24"
        "identify the retained law and remainder with the controlled phase-function match"
        .reconstructedStep]
  | .deriveEffectiveResult =>
      [pageRange "21-24" "transfer the trial expansion to the exact phase coefficients and retain the shape-independent approximation"
        .reconstructedStep]
  | .supplyIntrinsicCalculation =>
      [pageRange "23-26" "define and calculate intrinsic ranges"
        .reconstructedStep]
  | .stateIntrinsicInterpretation =>
      [journalPage 26 "explain why measured r0 does not identify shape"]
  | .deriveIntrinsicResult =>
      [pageRange "25-26" "assemble the shape-underdetermination result"]
  | .deriveReductionEmergenceResult =>
      [journalPage 19
        "interpret equivalent selected low-energy fits with different higher coefficients as derivational reduction without unique microrecovery"
          .reconstructedStep,
       pageRange "25-26"
        "retain distinct square and Yukawa realizers and unresolved shape information"
          .reconstructedStep]
  | .supplyBoundCalculation =>
      [pageRange "26-27" "supply the actual radial boundary behavior, source growing coefficient, continued quartic remainder bound, and a sufficient small-range branch with a selected relative-error budget; do not supply the finished iteration"
        .reconstructedStep]
  | .deriveBoundResult =>
      [pageRange "26-27" "derive the S zero and cotangent condition from radial decay, derive equation (5.3) with quantitative relative error, and derive the two equation-(5.5) corrections with their computed order-r0^3 alpha^4 remainder"
        .reconstructedStep]
  | .retainBoundStateFormulaPackage =>
      [pageRange "26-27"
        "retain the printed pole and effective-range bound-state formula package"
        .reconstructedStep]
  | .stateTripletSetup =>
      [pageRange "28-30" "supply the three measured inputs"]
  | .supplyTripletCalculation =>
      [pageRange "28-30" "extract the triplet range"
        .reconstructedStep]
  | .deriveTripletResult =>
      [journalPage 30 "quote preferred value and outer limits"]
  | .stateSingletAssessment =>
      [pageRange "28-31" "assess fast-neutron data and systematics"]
  | .deriveSingletResult =>
      [journalPage 31 "retain underdetermination and measurement prospect"]
  | .supplyHigherCalculation =>
      [pageRange "31-35" "calculate the shape coefficient"
        .reconstructedStep]
  | .stateHigherInterpretation =>
      [pageRange "33-36" "preserve data and tensor-force qualifications"]
  | .deriveHigherResult =>
      [pageRange "34-36" "assemble the qualified shape conclusion"]
  | .supplyHigherDeuteronCalculation =>
      [pageRange "34-37"
        "derive equations (8.1)-(8.2), the shape-conditioned plots, and Table V interpolation formulas"
        .reconstructedStep]
  | .stateHigherDeuteronInterpretation =>
      [pageRange "35-36"
        "retain the conditional dependence on an assumed well shape"]
  | .deriveHigherDeuteronResult =>
      [pageRange "34-37"
        "assemble the higher-order deuteron assessment"]
  | .realizeSharedReduction =>
      [pageRange "21-24, 31-35"
        "identify the repeated low-energy effective-range inference"
        .reconstructedStep]
  | .retainPaperScope =>
      [pageRange "20, 36" "retain the two deferred extensions"]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble all substantive routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def variationalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .variationalFoundation, kind := .stationaryScatteringFunctional,
    dependsOn := [],
    steps := [.stateVariationalSetup, .supplyVariationalCalculation,
      .deriveVariationalResult],
    outputs := [.variationalResult] }

def effectiveRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .effectiveRangeReduction, kind := .controlledZeroEnergyReduction,
    dependsOn := [.variationalFoundation],
    steps := [.stateEffectivePhysicalSetup, .stateEffectiveSetup,
      .supplyZeroEnergyControl,
      .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge,
      .deriveEffectiveResult],
    outputs := [.effectiveResult] }

def intrinsicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .intrinsicRangeScope, kind := .lowEnergyShapeUnderdetermination,
    dependsOn := [.effectiveRangeReduction],
    steps := [.supplyIntrinsicCalculation, .stateIntrinsicInterpretation,
      .deriveIntrinsicResult, .deriveReductionEmergenceResult],
    outputs := [.intrinsicResult, .reductionEmergenceResult] }

def boundRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundStateContinuation, kind := .analyticBoundStateContinuation,
    dependsOn := [.effectiveRangeReduction],
    steps := [.supplyBoundCalculation, .deriveBoundResult,
      .retainBoundStateFormulaPackage],
    outputs := [.boundFormula, .boundResult] }

def tripletRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .tripletExtraction, kind := .empiricalTripletParameterExtraction,
    dependsOn := [.boundStateContinuation],
    steps := [.stateTripletSetup, .supplyTripletCalculation,
      .deriveTripletResult],
    outputs := [.tripletResult] }

def singletRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .singletAssessment, kind := .qualifiedSingletDataAssessment,
    dependsOn := [],
    steps := [.stateSingletAssessment, .deriveSingletResult],
    outputs := [.singletAssessment, .singletResult] }

def higherRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherOrderShape, kind := .higherOrderShapeSensitivity,
    dependsOn := [.effectiveRangeReduction],
    steps := [.supplyHigherCalculation, .stateHigherInterpretation,
      .deriveHigherResult],
    outputs := [.higherResult] }

def higherDeuteronRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherOrderDeuteronAssessment,
    kind := .higherOrderBoundStateParameterExtraction,
    dependsOn := [.tripletExtraction, .higherOrderShape,
      .intrinsicRangeScope],
    steps := [.supplyHigherDeuteronCalculation,
      .stateHigherDeuteronInterpretation, .deriveHigherDeuteronResult],
    outputs := [.higherDeuteronResult] }

def sharedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sharedEffectiveRange, kind := .sharedTechnicalRealization,
    dependsOn := [.effectiveRangeReduction, .higherOrderShape],
    steps := [.realizeSharedReduction],
    outputs := [.sharedReduction] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .paperScope, kind := .deferredPaperScope,
    dependsOn := [],
    steps := [.retainPaperScope],
    outputs := [.scope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.variationalFoundation, .effectiveRangeReduction,
      .intrinsicRangeScope, .boundStateContinuation, .tripletExtraction,
      .singletAssessment, .higherOrderShape,
      .higherOrderDeuteronAssessment, .paperScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [variationalRoute, effectiveRoute, intrinsicRoute, boundRoute,
    tripletRoute, singletRoute, higherRoute, higherDeuteronRoute, sharedRoute,
    scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Blatt-Jackson interpretation of neutron-proton scattering data"
    sources :=
      [originalPaper "complete APS version-of-record PDF"
        "original 20-page journal article archived locally"]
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

theorem bound_route_exposes_printed_pole_formula_package :
    boundRoute.steps =
        [.supplyBoundCalculation, .deriveBoundResult,
          .retainBoundStateFormulaPackage] ∧
      boundRoute.outputs = [.boundFormula, .boundResult] ∧
      argument.stepRule? .retainBoundStateFormulaPackage =
        some ([.boundResult], .boundFormula) ∧
      argument.ClaimReliesOnStep .boundFormula .deriveBoundResult := by
  decide

theorem routes_have_exact_predecessor_graph :
    variationalRoute.dependsOn = [] ∧
      effectiveRoute.dependsOn = [.variationalFoundation] ∧
      intrinsicRoute.dependsOn = [.effectiveRangeReduction] ∧
      boundRoute.dependsOn = [.effectiveRangeReduction] ∧
      tripletRoute.dependsOn = [.boundStateContinuation] ∧
      singletRoute.dependsOn = [] ∧
      higherRoute.dependsOn = [.effectiveRangeReduction] ∧
      higherDeuteronRoute.dependsOn =
        [.tripletExtraction, .higherOrderShape, .intrinsicRangeScope] ∧
      sharedRoute.dependsOn =
        [.effectiveRangeReduction, .higherOrderShape] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.variationalFoundation, .effectiveRangeReduction,
          .intrinsicRangeScope, .boundStateContinuation,
          .tripletExtraction, .singletAssessment, .higherOrderShape,
          .higherOrderDeuteronAssessment, .paperScope] := by
  native_decide

theorem staged_and_local_inputs_are_explicit :
    argument.stepRule? .stateVariationalSetup =
        some ([], .variationalSetup) ∧
      argument.stepRule? .stateEffectivePhysicalSetup =
        some ([], .effectivePhysicalSetup) ∧
      argument.stepRule? .stateEffectiveSetup =
        some ([.variationalResult, .effectivePhysicalSetup],
          .effectiveSetup) ∧
      argument.stepRule? .stateTripletSetup =
        some ([], .tripletSetup) ∧
      argument.stepRule? .stateSingletAssessment =
        some ([], .singletAssessment) ∧
      argument.stepRule? .retainPaperScope =
        some ([], .scope) := by
  native_decide

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyVariationalCalculation =
        some ([], .variationalCalculation) ∧
      argument.stepRule? .supplyZeroEnergyControl =
        some ([], .zeroEnergyControl) ∧
      argument.stepRule? .supplyEffectiveCalculation =
        some ([], .effectiveCalculation) ∧
      argument.stepRule? .stateEffectiveIdentificationBridge =
        some ([], .effectiveIdentification) ∧
      argument.stepRule? .supplyIntrinsicCalculation =
        some ([], .intrinsicCalculation) ∧
      argument.stepRule? .stateIntrinsicInterpretation =
        some ([], .intrinsicInterpretation) ∧
      argument.stepRule? .supplyBoundCalculation =
        some ([], .boundCalculation) ∧
      argument.stepRule? .supplyTripletCalculation =
        some ([], .tripletCalculation) ∧
      argument.stepRule? .supplyHigherCalculation =
        some ([], .higherCalculation) ∧
      argument.stepRule? .stateHigherInterpretation =
        some ([], .higherInterpretation) ∧
      argument.stepRule? .supplyHigherDeuteronCalculation =
        some ([], .higherDeuteronCalculation) ∧
      argument.stepRule? .stateHigherDeuteronInterpretation =
        some ([], .higherDeuteronInterpretation) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveVariationalResult =
        some ([.variationalSetup, .variationalCalculation],
          .variationalResult) ∧
      argument.stepRule? .deriveEffectiveResult =
        some ([.effectiveSetup, .zeroEnergyControl,
          .effectiveCalculation, .effectiveIdentification],
          .effectiveResult) ∧
      argument.stepRule? .deriveIntrinsicResult =
        some ([.effectiveResult, .intrinsicCalculation,
          .intrinsicInterpretation], .intrinsicResult) ∧
      argument.stepRule? .deriveReductionEmergenceResult =
        some ([.intrinsicResult], .reductionEmergenceResult) ∧
      argument.stepRule? .deriveBoundResult =
        some ([.effectiveResult, .boundCalculation], .boundResult) ∧
      argument.stepRule? .retainBoundStateFormulaPackage =
        some ([.boundResult], .boundFormula) ∧
      argument.stepRule? .deriveTripletResult =
        some ([.tripletSetup, .boundResult, .tripletCalculation],
          .tripletResult) ∧
      argument.stepRule? .deriveSingletResult =
        some ([.singletAssessment], .singletResult) ∧
      argument.stepRule? .deriveHigherResult =
        some ([.effectiveResult, .higherCalculation,
          .higherInterpretation], .higherResult) ∧
      argument.stepRule? .deriveHigherDeuteronResult =
        some ([.tripletResult, .higherResult, .intrinsicResult,
          .higherDeuteronCalculation, .higherDeuteronInterpretation],
          .higherDeuteronResult) ∧
      argument.stepRule? .realizeSharedReduction =
        some ([.effectiveResult, .higherResult], .sharedReduction) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.variationalResult, .effectiveResult, .intrinsicResult,
          .reductionEmergenceResult, .boundResult, .tripletResult,
          .singletAssessment, .higherResult, .higherDeuteronResult, .scope],
          .completeResult) := by
  native_decide

theorem output_led_results_consume_prior_calculation_outputs :
    argument.stepRule? .deriveEffectiveResult =
        some ([.effectiveSetup, .zeroEnergyControl, .effectiveCalculation,
          .effectiveIdentification],
          .effectiveResult) ∧
      argument.stepRule? .deriveBoundResult =
        some ([.effectiveResult, .boundCalculation], .boundResult) ∧
        argument.stepRule? .retainBoundStateFormulaPackage =
          some ([.boundResult], .boundFormula) ∧
          argument.stepRule? .deriveTripletResult =
          some ([.tripletSetup, .boundResult, .tripletCalculation],
            .tripletResult) ∧
          argument.stepRule? .deriveHigherResult =
            some ([.effectiveResult, .higherCalculation,
              .higherInterpretation], .higherResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .effectiveResult .deriveVariationalResult ∧
      argument.ClaimReliesOnStep
        .intrinsicResult .deriveEffectiveResult ∧
      argument.ClaimReliesOnStep
        .reductionEmergenceResult .deriveIntrinsicResult ∧
      argument.ClaimReliesOnStep
        .boundResult .deriveEffectiveResult ∧
      argument.ClaimReliesOnStep
        .boundFormula .deriveBoundResult ∧
      argument.ClaimReliesOnStep
        .tripletResult .deriveBoundResult ∧
      argument.ClaimReliesOnStep
        .higherResult .deriveEffectiveResult ∧
      argument.ClaimReliesOnStep
        .higherDeuteronResult .deriveTripletResult ∧
      argument.ClaimReliesOnStep
        .higherDeuteronResult .deriveHigherResult ∧
      argument.ClaimReliesOnStep
        .higherDeuteronResult .deriveIntrinsicResult ∧
      argument.ClaimReliesOnStep
        .sharedReduction .deriveEffectiveResult ∧
      argument.ClaimReliesOnStep
        .sharedReduction .deriveHigherResult := by
  native_decide

theorem complete_result_depends_on_every_retained_branch :
    argument.ClaimReliesOnStep
        .completeResult .deriveVariationalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveEffectiveResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveIntrinsicResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveReductionEmergenceResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveBoundResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveTripletResult ∧
      argument.ClaimReliesOnStep
        .completeResult .stateSingletAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveHigherResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveHigherDeuteronResult ∧
      argument.ClaimReliesOnStep
        .completeResult .retainPaperScope := by
  native_decide

theorem reduction_emergence_result_is_substantive_scoped_conclusion :
    argument.claimRole? .reductionEmergenceResult =
        some .mainConclusion ∧
      argument.stepRule? .deriveReductionEmergenceResult =
        some ([.intrinsicResult], .reductionEmergenceResult) ∧
      argument.ClaimReliesOnJustification
        .reductionEmergenceResult .interpretiveInference := by
  native_decide

theorem effective_result_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .effectiveResult .controlledApproximation := by
  native_decide

theorem effective_result_retains_identification_bridge :
    argument.ClaimReliesOnJustification
      .effectiveResult .interpretiveInference := by
  native_decide

theorem triplet_result_retains_imported_data_status :
    argument.ClaimReliesOnJustification
      .tripletResult .importedResult := by
  native_decide

theorem reduction_emergence_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .reductionEmergenceResult .interpretiveInference := by
  native_decide

theorem higher_result_retains_open_tensor_scope :
    argument.ClaimReliesOnJustification
      .higherResult .openObligation := by
  native_decide

theorem higher_deuteron_result_retains_empirical_and_open_scope :
    argument.ClaimReliesOnJustification
        .higherDeuteronResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .higherDeuteronResult .openObligation := by
  native_decide

theorem complete_result_retains_deferred_scope :
    argument.ClaimReliesOnJustification
      .completeResult .deferredCalculation := by
  native_decide

end PhysicsLogic.Papers.BlattJackson1949
