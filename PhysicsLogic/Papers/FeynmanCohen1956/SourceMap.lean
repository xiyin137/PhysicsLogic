import PhysicsLogic.Logic.Route

/-!
# Feynman-Cohen 1956 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local proposition-valued formalization. The map follows the complete
article rather than collapsing its diffraction, approximation, variational,
regime, and interpretive arguments into one calculation node.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace PhysicsLogic.Papers.FeynmanCohen1956

open PhysicsLogic.Logic

inductive Atom where
  | landauSpectrumBenchmark
  | simpleTrialSetup
  | simpleTrialCalculation
  | establishedSimpleTrialBenchmark
  | equationNineFormulaPackage
  | localizedPacketDiagnosisCalculation
  | establishedLocalizedPacketDiagnosis
  | returnFlowMechanismCalculation
  | establishedReturnFlowMechanism
  | backflowTrialCalculation
  | establishedBackflowTrial
  | vortexInterpretationAssessment
  | establishedQualifiedVortexInterpretation
  | establishedDiffractionDataScope
  | establishedCorrelationIdentityScope
  | kirkwoodCorrectionCalculation
  | establishedKirkwoodCorrection
  | correlationRemainderCalculation
  | establishedControlledCorrelationInputs
  | improvedNormCalculation
  | establishedImprovedNorm
  | improvedNumeratorCalculation
  | establishedImprovedNumerator
  | improvedVariationalCalculation
  | establishedImprovedVariationalSpectrum
  | equationSixtyOneFormulaPackage
  | optimizedGapCalculation
  | establishedOptimizedRotonGap
  | equationSixtyThreeFormulaPackage
  | momentumRegimeAssessment
  | establishedMomentumRegimeScope
  | accuracyAssessmentCalculation
  | establishedAccuracyAssessment
  | thermodynamicScopeAssessment
  | establishedThermodynamicScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | landauBenchmark
  | simpleSetup
  | simpleCalculation
  | simpleBenchmark
  | simpleFormula
  | packetCalculation
  | packetDiagnosis
  | mechanismCalculation
  | returnFlowMechanism
  | trialCalculation
  | backflowTrial
  | vortexAssessment
  | vortexInterpretation
  | diffractionData
  | correlationIdentities
  | kirkwoodCalculation
  | kirkwoodCorrection
  | remainderCalculation
  | controlledCorrelations
  | normCalculation
  | improvedNorm
  | numeratorCalculation
  | improvedNumerator
  | variationalCalculation
  | improvedSpectrum
  | spectrumFormula
  | optimizationCalculation
  | optimizedGap
  | gapFormula
  | regimeAssessment
  | momentumScope
  | accuracyCalculation
  | accuracyAssessment
  | thermodynamicAssessment
  | thermodynamicScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateLandauBenchmark
  | stateSimpleSetup
  | importSimpleCalculation
  | deriveSimpleBenchmark
  | retainEquationNineFormulaPackage
  | importPacketCalculation
  | derivePacketDiagnosis
  | importMechanismCalculation
  | deriveReturnFlowMechanism
  | importTrialCalculation
  | deriveBackflowTrial
  | importVortexAssessment
  | deriveVortexInterpretation
  | stateDiffractionData
  | stateCorrelationIdentities
  | importKirkwoodCalculation
  | deriveKirkwoodCorrection
  | importRemainderCalculation
  | deriveControlledCorrelations
  | importNormCalculation
  | deriveImprovedNorm
  | importNumeratorCalculation
  | deriveImprovedNumerator
  | importVariationalCalculation
  | deriveImprovedSpectrum
  | retainEquationSixtyOneFormulaPackage
  | importOptimizationCalculation
  | deriveOptimizedGap
  | retainEquationSixtyThreeFormulaPackage
  | importRegimeAssessment
  | deriveMomentumScope
  | importAccuracyCalculation
  | deriveAccuracyAssessment
  | importThermodynamicAssessment
  | deriveThermodynamicScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | landauBenchmark
  | simpleTrial
  | localizedPacket
  | returnFlowMechanism
  | backflowTrial
  | vortexInterpretation
  | diffractionData
  | correlationIdentities
  | kirkwoodCorrection
  | correlationRemainders
  | improvedNorm
  | improvedNumerator
  | variationalSpectrum
  | optimizedGap
  | momentumRegimes
  | accuracyAssessment
  | thermodynamicScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | inheritedSpectrumAndThermodynamicBenchmark
  | densityModeVariationalBenchmark
  | localizedPacketContinuityDiagnosis
  | currentConservingReturnFlowMechanism
  | symmetrizedLinearizedTrialConstruction
  | qualifiedVortexRingInterpretation
  | diffractionInputControl
  | zeroTemperatureCorrelationIdentities
  | correctedKirkwoodApproximation
  | residualCorrelationIntegralControl
  | normalizationCalculation
  | energyNumeratorCalculation
  | momentumSectorVariationalComparison
  | returnFlowOptimizationAndGap
  | momentumRegimeQualification
  | numericalErrorBudget
  | thermodynamicQualification
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. P. Feynman and M. Cohen, Energy Spectrum of the Excitations in Liquid Helium, Physical Review 102 (1956) 1189-1204"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .landauBenchmark .landauSpectrumBenchmark .setupPremise
      [originalPaper "pp. 1189-1190, Sec. 1"
        "state Landau's phonon-maximum-roton-rise spectrum, the rotational interpretation of rotons, and the thermodynamic 9.6 K gap"],

    paperClaim .simpleSetup .simpleTrialSetup .setupPremise
      [originalPaper "pp. 1189-1190, Sec. 2, Eqs. (1)-(5)"
        "select the ground state, nonzero momentum, density mode, and periodic boundary condition"],
    paperClaim .simpleCalculation .simpleTrialCalculation .intermediate
      [originalPaper "pp. 1189-1191, Eqs. (5)-(9) and footnote 7"
        "calculate the printed equation-(9) density-mode energy, orthogonality, center-of-mass exclusion, exact phonon limit, and roton discrepancy"],
    paperClaim .simpleBenchmark .establishedSimpleTrialBenchmark .mainConclusion
      [originalPaper "pp. 1189-1191"
        "establish the full simple-trial benchmark against Landau's spectrum"
        .reconstructedStep],
    paperClaim .simpleFormula .equationNineFormulaPackage .intermediate
      [originalPaper "pp. 1189-1191, Eq. (9)"
        "retain the selected density-mode energy formula package"],

    paperClaim .packetCalculation .localizedPacketDiagnosisCalculation
      .intermediate
      [originalPaper "p. 1191, Sec. 3, Eqs. (10)-(13)"
        "construct a localized packet, identify its group motion and directed current without appreciable density localization, and apply stationary continuity"],
    paperClaim .packetDiagnosis .establishedLocalizedPacketDiagnosis
      .mainConclusion
      [originalPaper "p. 1191"
        "establish that the simple localized excitation fails stationary current conservation"
        .reconstructedStep],

    paperClaim .mechanismCalculation .returnFlowMechanismCalculation
      .intermediate
      [originalPaper "pp. 1191-1192, Eqs. (14)-(19)"
        "vary the return-flow phase with its boundary condition, lower the energy, and compare with the foreign-atom calculation and classical strength"],
    paperClaim .returnFlowMechanism .establishedReturnFlowMechanism
      .mainConclusion
      [originalPaper "pp. 1191-1192"
        "establish current-conserving backflow as the physical correction mechanism"
        .reconstructedStep],

    paperClaim .trialCalculation .backflowTrialCalculation .intermediate
      [originalPaper "pp. 1192-1193, Eqs. (20)-(21)"
        "symmetrize the identical-particle return-flow state, linearize its phase factor, estimate the linearization effect, and retain momentum-sector admissibility"],
    paperClaim .backflowTrial .establishedBackflowTrial .mainConclusion
      [originalPaper "pp. 1192-1193"
        "establish the exact and tractable correlated many-body trial constructions"
        .reconstructedStep],

    paperClaim .vortexAssessment .vortexInterpretationAssessment
      .intermediate
      [originalPaper "p. 1192, discussion after Eq. (21)"
        "qualify the atom-sized vortex-ring picture by distributed return flow, no macroscopic drift, quantum-delocalized position, and enhanced inertia"],
    paperClaim .vortexInterpretation
      .establishedQualifiedVortexInterpretation .mainConclusion
      [originalPaper "p. 1192"
        "retain the vortex-ring picture as a qualified interpretation, not exact microscopic ontology"
        .reconstructedStep],

    paperClaim .diffractionData .establishedDiffractionDataScope .setupPremise
      [originalPaper "pp. 1193-1200 and 1202, Sec. 5 and Appendix A"
        "take pair data from diffraction, adjust normalization, extrapolate low momentum to zero temperature, retain large-momentum uncertainty, and design insensitive integrals"],
    paperClaim .correlationIdentities .establishedCorrelationIdentityScope
      .setupPremise
      [originalPaper "pp. 1203-1204, Appendix B, Eqs. (68)-(72)"
        "derive the pair-counting identity, use the believed three-body identity, record the absence of rigorous proof, and test its limiting behavior"],

    paperClaim .kirkwoodCalculation .kirkwoodCorrectionCalculation
      .intermediate
      [originalPaper "pp. 1194-1199, Eqs. (30)-(55)"
        "use Kirkwood superposition, derive the exact error expression, estimate its correction, and bound the residual gap effect"],
    paperClaim .kirkwoodCorrection .establishedKirkwoodCorrection
      .mainConclusion
      [originalPaper "pp. 1195-1199"
        "establish the corrected rather than bare Kirkwood input"
        .reconstructedStep],

    paperClaim .remainderCalculation .correlationRemainderCalculation
      .intermediate
      [originalPaper "pp. 1193-1200, Eqs. (22)-(60)"
        "compare methods for low-order integrals, estimate or omit higher terms, perform the quadratures, and retain approximation uncertainty"],
    paperClaim .controlledCorrelations .establishedControlledCorrelationInputs
      .mainConclusion
      [originalPaper "pp. 1193-1200"
        "establish the controlled but nonexact correlation-integral inputs"
        .reconstructedStep],

    paperClaim .normCalculation .improvedNormCalculation .intermediate
      [originalPaper "pp. 1193-1200, Eqs. (22), (58)-(60)"
        "calculate the improved-state normalization and establish the nonzero denominator in the stated range"],
    paperClaim .improvedNorm .establishedImprovedNorm .mainConclusion
      [originalPaper "pp. 1199-1200"
        "establish the selected nonzero normalization weight"
        .reconstructedStep],

    paperClaim .numeratorCalculation .improvedNumeratorCalculation
      .intermediate
      [originalPaper "pp. 1193-1200, Eqs. (23)-(28), (56)-(57)"
        "calculate the separate correlation-corrected energy numerator"],
    paperClaim .improvedNumerator .establishedImprovedNumerator
      .mainConclusion
      [originalPaper "pp. 1199-1200"
        "establish the selected energy numerator independently of normalization"
        .reconstructedStep],

    paperClaim .variationalCalculation .improvedVariationalCalculation
      .intermediate
      [originalPaper "p. 1200, Eqs. (61)-(62)"
        "retain the printed equation-(61) backflow quotient, identify it with the trial-energy ratio, and apply fixed-momentum variational ordering"],
    paperClaim .improvedSpectrum .establishedImprovedVariationalSpectrum
      .mainConclusion
      [originalPaper "pp. 1200-1201"
        "establish the improved spectrum as an upper bound, not an exact eigenvalue"
        .reconstructedStep],
    paperClaim .spectrumFormula .equationSixtyOneFormulaPackage
      .intermediate
      [originalPaper "p. 1200, Eq. (61)"
        "retain the selected improved variational-energy formula package"],

    paperClaim .optimizationCalculation .optimizedGapCalculation
      .intermediate
      [originalPaper "pp. 1200-1201, Eq. (63) and Figs. 5-6"
        "optimize the return-flow strength near the classical value and retain equation (63)'s 1.85 inverse-Angstrom momentum and 11.5 K minimum"],
    paperClaim .optimizedGap .establishedOptimizedRotonGap .mainConclusion
      [originalPaper "p. 1201"
        "establish the optimized roton-gap result while retaining variational status"
        .reconstructedStep],
    paperClaim .gapFormula .equationSixtyThreeFormulaPackage .intermediate
      [originalPaper "pp. 1200-1201, Eq. (63)"
        "retain the selected optimized roton-gap formula package"],

    paperClaim .regimeAssessment .momentumRegimeAssessment .intermediate
      [originalPaper "pp. 1196 and 1200-1201"
        "separate the exact small-momentum limit, numerical intermediate range, lower two-excitation high-momentum state, linearized return to the simple spectrum, and uncalculated nonlinear conjecture"],
    paperClaim .momentumScope .establishedMomentumRegimeScope
      .mainConclusion
      [originalPaper "pp. 1196, 1200-1201"
        "establish the momentum-scoped spectrum and reject the computed high-momentum branch as the lowest spectrum"
        .reconstructedStep],

    paperClaim .accuracyCalculation .accuracyAssessmentCalculation
      .intermediate
      [originalPaper "p. 1201, Sec. 7"
        "combine the stated three-body, four-body, and large-momentum data errors, report the 10.9-12.1 K interval, and distinguish energy accuracy from wave-function accuracy"],
    paperClaim .accuracyAssessment .establishedAccuracyAssessment
      .mainConclusion
      [originalPaper "pp. 1201-1202"
        "establish the numerical error budget and qualified physical-description judgment"
        .reconstructedStep],

    paperClaim .thermodynamicAssessment .thermodynamicScopeAssessment
      .intermediate
      [originalPaper "pp. 1201-1202, Fig. 6 and Sec. 8"
        "retain the too-small roton curvature, lower hump, high-population failure of the independent-excitation gas, and expected thermodynamic improvement"],
    paperClaim .thermodynamicScope .establishedThermodynamicScope
      .mainConclusion
      [originalPaper "pp. 1201-1202"
        "establish the paper's qualified thermodynamic consequences"
        .reconstructedStep],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 1189-1204"
        "assemble all seventeen substantive routes into the complete scoped result"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLandauBenchmark, premises := [],
      conclusion := .landauBenchmark, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateSimpleSetup, premises := [],
      conclusion := .simpleSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .importSimpleCalculation, premises := [],
      conclusion := .simpleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSimpleBenchmark,
      premises := [.landauBenchmark, .simpleSetup, .simpleCalculation],
      conclusion := .simpleBenchmark, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainEquationNineFormulaPackage,
      premises := [.simpleBenchmark],
      conclusion := .simpleFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .importPacketCalculation, premises := [],
      conclusion := .packetCalculation, inference := .computation,
      justification := .physicalPrinciple },
    { id := .derivePacketDiagnosis,
      premises := [.simpleBenchmark, .packetCalculation],
      conclusion := .packetDiagnosis, inference := .logicalComposition,
      justification := .physicalPrinciple },

    { id := .importMechanismCalculation, premises := [],
      conclusion := .mechanismCalculation, inference := .computation,
      justification := .physicalPrinciple },
    { id := .deriveReturnFlowMechanism,
      premises := [.packetDiagnosis, .mechanismCalculation],
      conclusion := .returnFlowMechanism, inference := .logicalComposition,
      justification := .physicalPrinciple },

    { id := .importTrialCalculation, premises := [],
      conclusion := .trialCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveBackflowTrial,
      premises := [.returnFlowMechanism, .trialCalculation],
      conclusion := .backflowTrial, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .importVortexAssessment, premises := [],
      conclusion := .vortexAssessment, inference := .computation,
      justification := .interpretiveInference },
    { id := .deriveVortexInterpretation,
      premises := [.backflowTrial, .vortexAssessment],
      conclusion := .vortexInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateDiffractionData, premises := [],
      conclusion := .diffractionData, inference := .introduce,
      justification := .importedResult },
    { id := .stateCorrelationIdentities, premises := [],
      conclusion := .correlationIdentities, inference := .introduce,
      justification := .controlledApproximation },

    { id := .importKirkwoodCalculation, premises := [],
      conclusion := .kirkwoodCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveKirkwoodCorrection,
      premises := [.diffractionData, .correlationIdentities,
        .kirkwoodCalculation],
      conclusion := .kirkwoodCorrection,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .importRemainderCalculation, premises := [],
      conclusion := .remainderCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveControlledCorrelations,
      premises := [.kirkwoodCorrection, .remainderCalculation],
      conclusion := .controlledCorrelations,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .importNormCalculation, premises := [],
      conclusion := .normCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveImprovedNorm,
      premises := [.backflowTrial, .controlledCorrelations,
        .normCalculation],
      conclusion := .improvedNorm, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .importNumeratorCalculation, premises := [],
      conclusion := .numeratorCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveImprovedNumerator,
      premises := [.backflowTrial, .controlledCorrelations,
        .numeratorCalculation],
      conclusion := .improvedNumerator, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .importVariationalCalculation, premises := [],
      conclusion := .variationalCalculation, inference := .computation,
      justification := .physicalPrinciple },
    { id := .deriveImprovedSpectrum,
      premises := [.improvedNorm, .improvedNumerator,
        .variationalCalculation],
      conclusion := .improvedSpectrum, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .retainEquationSixtyOneFormulaPackage,
      premises := [.improvedSpectrum],
      conclusion := .spectrumFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .importOptimizationCalculation, premises := [],
      conclusion := .optimizationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveOptimizedGap,
      premises := [.improvedSpectrum, .optimizationCalculation],
      conclusion := .optimizedGap, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .retainEquationSixtyThreeFormulaPackage,
      premises := [.optimizedGap],
      conclusion := .gapFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .importRegimeAssessment, premises := [],
      conclusion := .regimeAssessment, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveMomentumScope,
      premises := [.optimizedGap, .regimeAssessment],
      conclusion := .momentumScope, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .importAccuracyCalculation, premises := [],
      conclusion := .accuracyCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveAccuracyAssessment,
      premises := [.controlledCorrelations, .optimizedGap,
        .accuracyCalculation],
      conclusion := .accuracyAssessment,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .importThermodynamicAssessment, premises := [],
      conclusion := .thermodynamicAssessment, inference := .computation,
      justification := .interpretiveInference },
    { id := .deriveThermodynamicScope,
      premises := [.optimizedGap, .momentumScope,
        .thermodynamicAssessment],
      conclusion := .thermodynamicScope,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .assembleCompleteResult,
      premises := [.simpleBenchmark, .packetDiagnosis,
        .returnFlowMechanism, .backflowTrial, .vortexInterpretation,
        .diffractionData, .correlationIdentities, .controlledCorrelations,
        .improvedSpectrum, .optimizedGap, .momentumScope,
        .accuracyAssessment, .thermodynamicScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateLandauBenchmark =>
      [originalPaper "pp. 1189-1190" "state the inherited spectral and thermodynamic benchmark"]
  | .stateSimpleSetup =>
      [originalPaper "pp. 1189-1190" "select the density-mode trial setup"]
  | .importSimpleCalculation =>
      [originalPaper "pp. 1189-1191, Eqs. (5)-(9)" "supply the simple variational calculation"]
  | .deriveSimpleBenchmark =>
      [originalPaper "pp. 1189-1191" "combine inherited spectrum, setup, and calculation" .reconstructedStep]
  | .retainEquationNineFormulaPackage =>
      [originalPaper "pp. 1189-1191, Eq. (9)"
        "retain the selected simple-trial source formula package"
        .reconstructedStep]
  | .importPacketCalculation =>
      [originalPaper "p. 1191, Eqs. (10)-(13)" "supply the localized-packet continuity calculation"]
  | .derivePacketDiagnosis =>
      [originalPaper "p. 1191" "derive failure of stationary current conservation" .reconstructedStep]
  | .importMechanismCalculation =>
      [originalPaper "pp. 1191-1192, Eqs. (14)-(19)" "supply variation and foreign-atom backflow calculations"]
  | .deriveReturnFlowMechanism =>
      [originalPaper "pp. 1191-1192" "establish the current-conserving mechanism" .reconstructedStep]
  | .importTrialCalculation =>
      [originalPaper "pp. 1192-1193, Eqs. (20)-(21)" "supply exact symmetrization and controlled linearization"]
  | .deriveBackflowTrial =>
      [originalPaper "pp. 1192-1193" "establish the admissible improved trial" .reconstructedStep]
  | .importVortexAssessment =>
      [originalPaper "p. 1192" "supply the qualified vortex-ring interpretation"]
  | .deriveVortexInterpretation =>
      [originalPaper "p. 1192" "retain interpretation without ontological identification" .reconstructedStep]
  | .stateDiffractionData =>
      [originalPaper "pp. 1193-1200, 1202" "state diffraction data treatment and its momentum-dependent uncertainty"]
  | .stateCorrelationIdentities =>
      [originalPaper "pp. 1203-1204, Appendix B" "state exact and believed zero-temperature identities with proof status"]
  | .importKirkwoodCalculation =>
      [originalPaper "pp. 1194-1199" "supply the corrected Kirkwood calculation"]
  | .deriveKirkwoodCorrection =>
      [originalPaper "pp. 1195-1199" "establish the corrected three-body input" .reconstructedStep]
  | .importRemainderCalculation =>
      [originalPaper "pp. 1193-1200" "supply remaining integral evaluations, estimates, and omissions"]
  | .deriveControlledCorrelations =>
      [originalPaper "pp. 1193-1200" "establish controlled correlation inputs" .reconstructedStep]
  | .importNormCalculation =>
      [originalPaper "pp. 1193-1200, Eqs. (22), (58)-(60)" "supply normalization and denominator control"]
  | .deriveImprovedNorm =>
      [originalPaper "pp. 1199-1200" "establish the nonzero norm weight" .reconstructedStep]
  | .importNumeratorCalculation =>
      [originalPaper "pp. 1193-1200, Eqs. (23)-(28), (56)-(57)" "supply the energy numerator calculation"]
  | .deriveImprovedNumerator =>
      [originalPaper "pp. 1199-1200" "establish the selected numerator" .reconstructedStep]
  | .importVariationalCalculation =>
      [originalPaper "p. 1200, Eqs. (61)-(62)" "supply quotient identification and variational comparison"]
  | .deriveImprovedSpectrum =>
      [originalPaper "pp. 1200-1201" "establish the improved fixed-momentum upper bound" .reconstructedStep]
  | .retainEquationSixtyOneFormulaPackage =>
      [originalPaper "p. 1200, Eq. (61)"
        "retain the selected improved-spectrum source formula package"
        .reconstructedStep]
  | .importOptimizationCalculation =>
      [originalPaper "pp. 1200-1201, Eq. (63)" "supply strength optimization and gap calculation"]
  | .deriveOptimizedGap =>
      [originalPaper "p. 1201" "establish the optimized 11.5 K result" .reconstructedStep]
  | .retainEquationSixtyThreeFormulaPackage =>
      [originalPaper "pp. 1200-1201, Eq. (63)"
        "retain the selected optimized-gap source formula package"
        .reconstructedStep]
  | .importRegimeAssessment =>
      [originalPaper "pp. 1196, 1200-1201" "supply small-, intermediate-, and high-momentum qualifications"]
  | .deriveMomentumScope =>
      [originalPaper "pp. 1196, 1200-1201" "establish the momentum-scoped result" .reconstructedStep]
  | .importAccuracyCalculation =>
      [originalPaper "p. 1201, Sec. 7" "supply the three-source uncertainty budget"]
  | .deriveAccuracyAssessment =>
      [originalPaper "pp. 1201-1202" "establish numerical and wave-function accuracy scope" .reconstructedStep]
  | .importThermodynamicAssessment =>
      [originalPaper "pp. 1201-1202" "supply curvature, hump, and high-population thermodynamic assessment"]
  | .deriveThermodynamicScope =>
      [originalPaper "pp. 1201-1202" "establish qualified thermodynamic consequences" .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "pp. 1189-1204" "assemble the complete qualified argument" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def landauRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .landauBenchmark,
    kind := .inheritedSpectrumAndThermodynamicBenchmark,
    dependsOn := [], steps := [.stateLandauBenchmark],
    outputs := [.landauBenchmark] }

def simpleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .simpleTrial, kind := .densityModeVariationalBenchmark,
    dependsOn := [.landauBenchmark],
    steps := [.stateSimpleSetup, .importSimpleCalculation,
      .deriveSimpleBenchmark, .retainEquationNineFormulaPackage],
    outputs := [.simpleFormula, .simpleBenchmark] }

def packetRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localizedPacket, kind := .localizedPacketContinuityDiagnosis,
    dependsOn := [.simpleTrial],
    steps := [.importPacketCalculation, .derivePacketDiagnosis],
    outputs := [.packetDiagnosis] }

def mechanismRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .returnFlowMechanism,
    kind := .currentConservingReturnFlowMechanism,
    dependsOn := [.localizedPacket],
    steps := [.importMechanismCalculation, .deriveReturnFlowMechanism],
    outputs := [.returnFlowMechanism] }

def trialRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .backflowTrial, kind := .symmetrizedLinearizedTrialConstruction,
    dependsOn := [.returnFlowMechanism],
    steps := [.importTrialCalculation, .deriveBackflowTrial],
    outputs := [.backflowTrial] }

def vortexRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vortexInterpretation, kind := .qualifiedVortexRingInterpretation,
    dependsOn := [.backflowTrial],
    steps := [.importVortexAssessment, .deriveVortexInterpretation],
    outputs := [.vortexInterpretation] }

def diffractionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .diffractionData, kind := .diffractionInputControl,
    dependsOn := [], steps := [.stateDiffractionData],
    outputs := [.diffractionData] }

def identityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correlationIdentities,
    kind := .zeroTemperatureCorrelationIdentities,
    dependsOn := [], steps := [.stateCorrelationIdentities],
    outputs := [.correlationIdentities] }

def kirkwoodRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .kirkwoodCorrection, kind := .correctedKirkwoodApproximation,
    dependsOn := [.diffractionData, .correlationIdentities],
    steps := [.importKirkwoodCalculation, .deriveKirkwoodCorrection],
    outputs := [.kirkwoodCorrection] }

def remainderRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correlationRemainders,
    kind := .residualCorrelationIntegralControl,
    dependsOn := [.kirkwoodCorrection],
    steps := [.importRemainderCalculation, .deriveControlledCorrelations],
    outputs := [.controlledCorrelations] }

def normRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .improvedNorm, kind := .normalizationCalculation,
    dependsOn := [.backflowTrial, .correlationRemainders],
    steps := [.importNormCalculation, .deriveImprovedNorm],
    outputs := [.improvedNorm] }

def numeratorRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .improvedNumerator, kind := .energyNumeratorCalculation,
    dependsOn := [.backflowTrial, .correlationRemainders],
    steps := [.importNumeratorCalculation, .deriveImprovedNumerator],
    outputs := [.improvedNumerator] }

def variationalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .variationalSpectrum,
    kind := .momentumSectorVariationalComparison,
    dependsOn := [.improvedNorm, .improvedNumerator],
    steps := [.importVariationalCalculation, .deriveImprovedSpectrum,
      .retainEquationSixtyOneFormulaPackage],
    outputs := [.spectrumFormula, .improvedSpectrum] }

def optimizationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .optimizedGap, kind := .returnFlowOptimizationAndGap,
    dependsOn := [.variationalSpectrum],
    steps := [.importOptimizationCalculation, .deriveOptimizedGap,
      .retainEquationSixtyThreeFormulaPackage],
    outputs := [.gapFormula, .optimizedGap] }

def regimeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .momentumRegimes, kind := .momentumRegimeQualification,
    dependsOn := [.optimizedGap],
    steps := [.importRegimeAssessment, .deriveMomentumScope],
    outputs := [.momentumScope] }

def accuracyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .accuracyAssessment, kind := .numericalErrorBudget,
    dependsOn := [.correlationRemainders, .optimizedGap],
    steps := [.importAccuracyCalculation, .deriveAccuracyAssessment],
    outputs := [.accuracyAssessment] }

def thermodynamicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermodynamicScope, kind := .thermodynamicQualification,
    dependsOn := [.optimizedGap, .momentumRegimes],
    steps := [.importThermodynamicAssessment, .deriveThermodynamicScope],
    outputs := [.thermodynamicScope] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.simpleTrial, .localizedPacket, .returnFlowMechanism,
      .backflowTrial, .vortexInterpretation, .diffractionData,
      .correlationIdentities, .correlationRemainders, .variationalSpectrum,
      .optimizedGap, .momentumRegimes, .accuracyAssessment,
      .thermodynamicScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [landauRoute, simpleRoute, packetRoute, mechanismRoute, trialRoute,
    vortexRoute, diffractionRoute, identityRoute, kirkwoodRoute,
    remainderRoute, normRoute, numeratorRoute, variationalRoute,
    optimizationRoute, regimeRoute, accuracyRoute, thermodynamicRoute,
    completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Feynman-Cohen excitation spectrum in liquid helium (1956)"
    sources := [originalPaper "pp. 1189-1204" "complete original article"]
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

theorem formula_routes_expose_equations_nine_sixty_one_and_sixty_three :
    simpleRoute.steps =
        [.stateSimpleSetup, .importSimpleCalculation,
          .deriveSimpleBenchmark, .retainEquationNineFormulaPackage] /\
      simpleRoute.outputs = [.simpleFormula, .simpleBenchmark] /\
      argument.stepRule? .retainEquationNineFormulaPackage =
        some ([.simpleBenchmark], .simpleFormula) /\
      variationalRoute.steps =
        [.importVariationalCalculation, .deriveImprovedSpectrum,
          .retainEquationSixtyOneFormulaPackage] /\
      variationalRoute.outputs = [.spectrumFormula, .improvedSpectrum] /\
      argument.stepRule? .retainEquationSixtyOneFormulaPackage =
        some ([.improvedSpectrum], .spectrumFormula) /\
      optimizationRoute.steps =
        [.importOptimizationCalculation, .deriveOptimizedGap,
          .retainEquationSixtyThreeFormulaPackage] /\
      optimizationRoute.outputs = [.gapFormula, .optimizedGap] /\
      argument.stepRule? .retainEquationSixtyThreeFormulaPackage =
        some ([.optimizedGap], .gapFormula) := by
  decide

theorem routes_have_exact_predecessor_graph :
    landauRoute.dependsOn = [] ∧
      simpleRoute.dependsOn = [.landauBenchmark] ∧
        packetRoute.dependsOn = [.simpleTrial] ∧
          mechanismRoute.dependsOn = [.localizedPacket] ∧
            trialRoute.dependsOn = [.returnFlowMechanism] ∧
              vortexRoute.dependsOn = [.backflowTrial] ∧
                diffractionRoute.dependsOn = [] ∧
                  identityRoute.dependsOn = [] ∧
                    kirkwoodRoute.dependsOn =
                      [.diffractionData, .correlationIdentities] ∧
                      remainderRoute.dependsOn = [.kirkwoodCorrection] ∧
                        normRoute.dependsOn =
                          [.backflowTrial, .correlationRemainders] ∧
                          numeratorRoute.dependsOn =
                            [.backflowTrial, .correlationRemainders] ∧
                            variationalRoute.dependsOn =
                              [.improvedNorm, .improvedNumerator] ∧
                              optimizationRoute.dependsOn =
                                [.variationalSpectrum] ∧
                                regimeRoute.dependsOn = [.optimizedGap] ∧
                                  accuracyRoute.dependsOn =
                                    [.correlationRemainders, .optimizedGap] ∧
                                    thermodynamicRoute.dependsOn =
                                      [.optimizedGap, .momentumRegimes] ∧
                                      completeRoute.dependsOn =
                                        [.simpleTrial, .localizedPacket,
                                          .returnFlowMechanism, .backflowTrial,
                                          .vortexInterpretation,
                                          .diffractionData,
                                          .correlationIdentities,
                                          .correlationRemainders,
                                          .variationalSpectrum, .optimizedGap,
                                          .momentumRegimes,
                                          .accuracyAssessment,
                                          .thermodynamicScope] := by
  native_decide

theorem calculation_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .importSimpleCalculation =
        some ([], .simpleCalculation) ∧
      argument.stepRule? .importPacketCalculation =
        some ([], .packetCalculation) ∧
      argument.stepRule? .importMechanismCalculation =
        some ([], .mechanismCalculation) ∧
      argument.stepRule? .importTrialCalculation =
        some ([], .trialCalculation) ∧
      argument.stepRule? .importVortexAssessment =
        some ([], .vortexAssessment) ∧
      argument.stepRule? .importKirkwoodCalculation =
        some ([], .kirkwoodCalculation) ∧
      argument.stepRule? .importRemainderCalculation =
        some ([], .remainderCalculation) ∧
      argument.stepRule? .importNormCalculation =
        some ([], .normCalculation) ∧
      argument.stepRule? .importNumeratorCalculation =
        some ([], .numeratorCalculation) ∧
      argument.stepRule? .importVariationalCalculation =
        some ([], .variationalCalculation) ∧
      argument.stepRule? .importOptimizationCalculation =
        some ([], .optimizationCalculation) ∧
      argument.stepRule? .importRegimeAssessment =
        some ([], .regimeAssessment) ∧
      argument.stepRule? .importAccuracyCalculation =
        some ([], .accuracyCalculation) ∧
      argument.stepRule? .importThermodynamicAssessment =
        some ([], .thermodynamicAssessment) := by
  exact
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩

theorem root_inputs_are_independent_hypotheses :
    argument.stepRule? .stateLandauBenchmark =
        some ([], .landauBenchmark) ∧
      argument.stepRule? .stateSimpleSetup =
        some ([], .simpleSetup) ∧
      argument.stepRule? .stateDiffractionData =
        some ([], .diffractionData) ∧
      argument.stepRule? .stateCorrelationIdentities =
        some ([], .correlationIdentities) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSimpleBenchmark =
        some ([.landauBenchmark, .simpleSetup, .simpleCalculation],
          .simpleBenchmark) ∧
      argument.stepRule? .retainEquationNineFormulaPackage =
        some ([.simpleBenchmark], .simpleFormula) ∧
      argument.stepRule? .derivePacketDiagnosis =
        some ([.simpleBenchmark, .packetCalculation], .packetDiagnosis) ∧
      argument.stepRule? .deriveReturnFlowMechanism =
        some ([.packetDiagnosis, .mechanismCalculation],
          .returnFlowMechanism) ∧
      argument.stepRule? .deriveBackflowTrial =
        some ([.returnFlowMechanism, .trialCalculation], .backflowTrial) ∧
      argument.stepRule? .deriveVortexInterpretation =
        some ([.backflowTrial, .vortexAssessment], .vortexInterpretation) ∧
      argument.stepRule? .deriveKirkwoodCorrection =
        some ([.diffractionData, .correlationIdentities,
          .kirkwoodCalculation], .kirkwoodCorrection) ∧
      argument.stepRule? .deriveControlledCorrelations =
        some ([.kirkwoodCorrection, .remainderCalculation],
          .controlledCorrelations) ∧
      argument.stepRule? .deriveImprovedNorm =
        some ([.backflowTrial, .controlledCorrelations, .normCalculation],
          .improvedNorm) ∧
      argument.stepRule? .deriveImprovedNumerator =
        some ([.backflowTrial, .controlledCorrelations,
          .numeratorCalculation], .improvedNumerator) ∧
      argument.stepRule? .deriveImprovedSpectrum =
        some ([.improvedNorm, .improvedNumerator, .variationalCalculation],
          .improvedSpectrum) ∧
      argument.stepRule? .retainEquationSixtyOneFormulaPackage =
        some ([.improvedSpectrum], .spectrumFormula) ∧
      argument.stepRule? .deriveOptimizedGap =
        some ([.improvedSpectrum, .optimizationCalculation], .optimizedGap) ∧
      argument.stepRule? .retainEquationSixtyThreeFormulaPackage =
        some ([.optimizedGap], .gapFormula) ∧
      argument.stepRule? .deriveMomentumScope =
        some ([.optimizedGap, .regimeAssessment], .momentumScope) ∧
      argument.stepRule? .deriveAccuracyAssessment =
        some ([.controlledCorrelations, .optimizedGap, .accuracyCalculation],
          .accuracyAssessment) ∧
      argument.stepRule? .deriveThermodynamicScope =
        some ([.optimizedGap, .momentumScope, .thermodynamicAssessment],
          .thermodynamicScope) := by
  exact
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩

theorem complete_result_applies_all_selected_outputs :
    argument.stepRule? .assembleCompleteResult =
      some ([.simpleBenchmark, .packetDiagnosis, .returnFlowMechanism,
        .backflowTrial, .vortexInterpretation, .diffractionData,
        .correlationIdentities, .controlledCorrelations, .improvedSpectrum,
        .optimizedGap, .momentumScope, .accuracyAssessment,
        .thermodynamicScope], .completeResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .simpleFormula .deriveSimpleBenchmark ∧
      argument.ClaimReliesOnStep
        .packetDiagnosis .deriveSimpleBenchmark ∧
      argument.ClaimReliesOnStep
        .returnFlowMechanism .derivePacketDiagnosis ∧
      argument.ClaimReliesOnStep
        .backflowTrial .deriveReturnFlowMechanism ∧
      argument.ClaimReliesOnStep
        .vortexInterpretation .deriveBackflowTrial ∧
      argument.ClaimReliesOnStep
        .kirkwoodCorrection .stateDiffractionData ∧
      argument.ClaimReliesOnStep
        .kirkwoodCorrection .stateCorrelationIdentities ∧
      argument.ClaimReliesOnStep
        .controlledCorrelations .deriveKirkwoodCorrection ∧
      argument.ClaimReliesOnStep
        .improvedNorm .deriveBackflowTrial ∧
      argument.ClaimReliesOnStep
        .improvedNorm .deriveControlledCorrelations ∧
      argument.ClaimReliesOnStep
        .improvedNumerator .deriveBackflowTrial ∧
      argument.ClaimReliesOnStep
        .improvedNumerator .deriveControlledCorrelations ∧
      argument.ClaimReliesOnStep
        .improvedSpectrum .deriveImprovedNorm ∧
      argument.ClaimReliesOnStep
        .improvedSpectrum .deriveImprovedNumerator ∧
      argument.ClaimReliesOnStep
        .spectrumFormula .deriveImprovedSpectrum ∧
      argument.ClaimReliesOnStep
        .optimizedGap .deriveImprovedSpectrum ∧
      argument.ClaimReliesOnStep
        .gapFormula .deriveOptimizedGap ∧
      argument.ClaimReliesOnStep
        .momentumScope .deriveOptimizedGap ∧
      argument.ClaimReliesOnStep
        .accuracyAssessment .deriveControlledCorrelations ∧
      argument.ClaimReliesOnStep
        .accuracyAssessment .deriveOptimizedGap ∧
      argument.ClaimReliesOnStep
        .thermodynamicScope .deriveOptimizedGap ∧
      argument.ClaimReliesOnStep
        .thermodynamicScope .deriveMomentumScope ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveVortexInterpretation ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveAccuracyAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveThermodynamicScope := by
  decide

theorem return_flow_result_retains_physical_principle :
    argument.ClaimReliesOnJustification
      .returnFlowMechanism .physicalPrinciple := by
  decide

theorem improved_spectrum_retains_controlled_approximations :
    argument.ClaimReliesOnJustification
      .improvedSpectrum .controlledApproximation := by
  decide

theorem complete_result_retains_experimental_input :
    argument.ClaimReliesOnJustification
      .completeResult .importedResult := by
  decide

theorem complete_result_retains_interpretive_scope :
    argument.ClaimReliesOnJustification
      .completeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.FeynmanCohen1956
