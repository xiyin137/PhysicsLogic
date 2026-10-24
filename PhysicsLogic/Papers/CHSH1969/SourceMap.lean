import PhysicsLogic.Logic.Route

/-!
# CHSH 1969 Source Map

This auxiliary module records primary-source provenance and paper order for
the proposition-valued formalization in `PhysicsLogic.Papers.CHSH1969`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CHSH1969

open PhysicsLogic.Logic

inductive Atom where
  | generalizedSetup
  | imperfectReferenceCorrelation
  | generalizedBellCalculation
  | generalizedBellInequalityEq1a
  | differenceCorrelationRepresentation
  | differenceBellInequalityEq1b

  | detectorAndFluxBridge
  | positiveNoPolarizerRate
  | countingRateTranslationCalculation
  | correlationRateIdentity
  | selectedSinglePolarizerRates
  | countingRateInequalityEq2a
  | differenceRateRepresentation
  | countingRateInequalityEq2b

  | controlledCalibrationDistributionDiffers
  | detectorCaveatCalculation
  | detectorBridgeNotIndependentlyEstablished
  | pathologicalDetectorResponseRequired

  | wuShaknovSetup
  | wuShaknovPartitionCalculation
  | noWuShaknovPartitionViolates
  | wuShaknovDataInsufficient

  | kocherComminsSetup
  | kocherComminsAssessmentCalculation
  | kocherComminsInequalityApplicable
  | kocherComminsDataInsufficient

  | cascadeAvailable
  | quantumCountingRateFormula
  | equationThreeQuantumRateFormula
  | selectedAnglesOptimal
  | quantumRateCalculation
  | selectedAnglesUseTwoOrientations
  | quantumRatesViolateEq2b

  | negligibleMinimumTransmission
  | equalMaximumEfficiencies
  | paperDesignCriterionEq4
  | apparatusDesignCalculation
  | apparatusCriterionSatisfied
  | uncoatedCalciteFeasible
  | coatingImprovesAcceptanceAndRate

  | decisiveExperimentCalculation
  | experimentDiscriminatesPredictions
deriving DecidableEq, Repr

inductive ClaimId where
  | setup
  | imperfectReference
  | generalizedCalculation
  | equation1a
  | differenceCorrelation
  | equation1b

  | detectorBridge
  | positiveReferenceRate
  | countingCalculation
  | rateIdentity
  | selectedSingleRates
  | equation2a
  | differenceRates
  | equation2b

  | calibrationDistribution
  | caveatCalculation
  | bridgeNotEstablished
  | pathologicalDetector

  | wsSetup
  | wsCalculation
  | wsNoPartitionViolation
  | wsInsufficient

  | kcSetup
  | kcCalculation
  | kcApplicable
  | kcInsufficient

  | cascade
  | quantumFormula
  | equationThreeFormula
  | optimalAngles
  | quantumCalculation
  | twoOrientations
  | quantumViolation

  | minimumTransmission
  | equalEfficiencies
  | designCriterion
  | apparatusCalculation
  | criterionSatisfied
  | calciteFeasible
  | coatingImprovement

  | decisiveCalculation
  | discrimination
deriving DecidableEq, Repr

inductive StepId where
  | stateGeneralizedSetup
  | stateImperfectReference
  | stateGeneralizedCalculation
  | deriveEquation1a
  | stateDifferenceCorrelation
  | deriveEquation1b

  | stateDetectorBridge
  | statePositiveReferenceRate
  | stateCountingCalculation
  | deriveRateIdentity
  | stateSelectedSingleRates
  | deriveEquation2a
  | stateDifferenceRates
  | deriveEquation2b

  | stateCalibrationDistribution
  | stateCaveatCalculation
  | deriveBridgeNotEstablished
  | derivePathologicalDetector

  | stateWsSetup
  | stateWsCalculation
  | deriveWsNoPartitionViolation
  | deriveWsInsufficient

  | stateKcSetup
  | stateKcCalculation
  | deriveKcApplicable
  | deriveKcInsufficient

  | stateCascade
  | stateQuantumFormula
  | deriveEquationThreeQuantumRateFormula
  | stateOptimalAngles
  | stateQuantumCalculation
  | deriveTwoOrientations
  | deriveQuantumViolation

  | stateMinimumTransmission
  | stateEqualEfficiencies
  | stateDesignCriterion
  | stateApparatusCalculation
  | deriveCriterionSatisfied
  | deriveCalciteFeasible
  | deriveCoatingImprovement

  | stateDecisiveCalculation
  | deriveDiscrimination
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "J. F. Clauser, M. A. Horne, A. Shimony, and R. A. Holt, Proposed Experiment to Test Local Hidden-Variable Theories (1969)"
    locator := locator
    relation := relation }

def source
    (pages description : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper (pages ++ ", " ++ description) relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .setup
      formula := .atom .generalizedSetup
      role := .setupPremise
      sources :=
        [source "p. 881"
          "correlated pairs, adjustable apparatus, binary channels, local deterministic responses, and setting-independent normalized distribution"
          .normalizedStatement] },
    { id := .imperfectReference
      formula := .atom .imperfectReferenceCorrelation
      role := .setupPremise
      sources :=
        [source "p. 881"
          "P(b',b)=1-delta with zero less than or equal to delta less than or equal to one"
          .directStatement] },
    { id := .generalizedCalculation
      formula := .atom .generalizedBellCalculation
      role := .intermediate
      sources :=
        [source "p. 881"
          "hidden-state partition and dichotomic algebra leading to equation (1a)"
          .reconstructedStep] },
    { id := .equation1a
      formula := .atom .generalizedBellInequalityEq1a
      role := .mainConclusion
      sources :=
        [source "p. 881" "generalized Bell inequality (1a)"
          .directStatement] },
    { id := .differenceCorrelation
      formula := .atom .differenceCorrelationRepresentation
      role := .setupPremise
      sources :=
        [source "p. 881"
          "correlation depends only on apparatus-parameter difference"
          .directStatement] },
    { id := .equation1b
      formula := .atom .differenceBellInequalityEq1b
      role := .mainConclusion
      sources :=
        [source "p. 881" "difference-form inequality (1b)"
          .directStatement] },

    { id := .detectorBridge
      formula := .atom .detectorAndFluxBridge
      role := .setupPremise
      sources :=
        [source "pp. 881-882"
          "emergence interpretation, removed polarizers, setting-independent conditional joint detection, and constant flux"
          .normalizedStatement] },
    { id := .positiveReferenceRate
      formula := .atom .positiveNoPolarizerRate
      role := .setupPremise
      sources :=
        [source "pp. 881-882"
          "nonzero coincidence rate with both polarizers removed"
          .normalizedStatement] },
    { id := .countingCalculation
      formula := .atom .countingRateTranslationCalculation
      role := .intermediate
      sources :=
        [source "pp. 881-882"
          "probability bookkeeping translating emergence correlations to rates"
          .reconstructedStep] },
    { id := .rateIdentity
      formula := .atom .correlationRateIdentity
      role := .intermediate
      sources :=
        [source "p. 882"
          "correlation expressed using coincidence and single-polarizer rates"
          .directStatement] },
    { id := .selectedSingleRates
      formula := .atom .selectedSinglePolarizerRates
      role := .setupPremise
      sources :=
        [source "p. 882, paragraph preceding (2a)"
          "conditional experimental constancy of the single-polarizer rates at the selected orientations"
          .normalizedStatement] },
    { id := .equation2a
      formula := .atom .countingRateInequalityEq2a
      role := .mainConclusion
      sources :=
        [source "p. 882" "counting-rate inequality (2a)"
          .directStatement] },
    { id := .differenceRates
      formula := .atom .differenceRateRepresentation
      role := .setupPremise
      sources :=
        [source "p. 882"
          "counting rates depend only on relative polarizer orientation"
          .normalizedStatement] },
    { id := .equation2b
      formula := .atom .countingRateInequalityEq2b
      role := .mainConclusion
      sources :=
        [source "p. 882" "relative-angle counting inequality (2b)"
          .directStatement] },

    { id := .calibrationDistribution
      formula := .atom .controlledCalibrationDistributionDiffers
      role := .setupPremise
      sources :=
        [source "footnote 8, pp. 883-884"
          "controlled calibration almost certainly samples a different hidden-variable distribution"
          .directStatement] },
    { id := .caveatCalculation
      formula := .atom .detectorCaveatCalculation
      role := .intermediate
      sources :=
        [source "footnote 8, pp. 883-884"
          "hidden-variable challenge to independent detector calibration"
          .reconstructedStep] },
    { id := .bridgeNotEstablished
      formula := .atom .detectorBridgeNotIndependentlyEstablished
      role := .interpretation
      sources :=
        [source "footnote 8, pp. 883-884"
          "the additional detector assumption remains experimentally challengeable"
          .directStatement] },
    { id := .pathologicalDetector
      formula := .atom .pathologicalDetectorResponseRequired
      role := .interpretation
      sources :=
        [source "footnote 8, p. 884"
          "only highly pathological detectors reconcile local emergence rates with quantum counting rates"
          .directStatement] },

    { id := .wsSetup
      formula := .atom .wuShaknovSetup
      role := .setupPremise
      sources :=
        [source "p. 882"
          "Wu-Shaknov Compton polarimetry lacks an intrinsic binary decision and weakly indexes linear polarization"
          .directStatement] },
    { id := .wsCalculation
      formula := .atom .wuShaknovPartitionCalculation
      role := .intermediate
      sources :=
        [source "p. 882 and footnote 9, p. 884"
          "joint scattering distribution checked over imposed binary partitions"
          .directStatement] },
    { id := .wsNoPartitionViolation
      formula := .atom .noWuShaknovPartitionViolates
      role := .mainConclusion
      sources :=
        [source "p. 882"
          "no partition of the scattering sphere can violate equation (2)"
          .directStatement] },
    { id := .wsInsufficient
      formula := .atom .wuShaknovDataInsufficient
      role := .interpretation
      sources :=
        [source "p. 882"
          "Wu-Shaknov gives no evidence against local hidden variables"
          .normalizedStatement] },

    { id := .kcSetup
      formula := .atom .kocherComminsSetup
      role := .setupPremise
      sources :=
        [source "p. 882"
          "Kocher-Commins uses direct polarizers but inefficient filters and only zero- and ninety-degree orientations"
          .directStatement] },
    { id := .kcCalculation
      formula := .atom .kocherComminsAssessmentCalculation
      role := .intermediate
      sources :=
        [source "p. 882"
          "assessment of Kocher-Commins against inequality (2b)"
          .reconstructedStep] },
    { id := .kcApplicable
      formula := .atom .kocherComminsInequalityApplicable
      role := .mainConclusion
      sources :=
        [source "p. 882"
          "inequality (2b) is applicable under a local hidden-variable theory"
          .directStatement] },
    { id := .kcInsufficient
      formula := .atom .kocherComminsDataInsufficient
      role := .interpretation
      sources :=
        [source "p. 882"
          "the published data do not suffice to test inequality (2b)"
          .directStatement] },

    { id := .cascade
      formula := .atom .cascadeAvailable
      role := .setupPremise
      sources :=
        [source "pp. 882-883"
          "zero-one-zero and zero-one-one electric-dipole calcium cascades"
          .directStatement] },
    { id := .quantumFormula
      formula := .atom .quantumCountingRateFormula
      role := .setupPremise
      sources :=
        [source "pp. 882-883"
          "quantum counting-rate formulas (3), finite angular acceptance, and polarizer efficiencies"
          .directStatement] },
    { id := .equationThreeFormula
      formula := .atom .equationThreeQuantumRateFormula
      role := .intermediate
      sources :=
        [source "pp. 882-883"
          "equation (3), F1, F2, and G1-G3 retain the normalized rate and finite-aperture formulas"
          .directStatement] },
    { id := .optimalAngles
      formula := .atom .selectedAnglesOptimal
      role := .setupPremise
      sources :=
        [source "p. 883"
          "greatest-violation angle triples for both cascades"
          .directStatement] },
    { id := .quantumCalculation
      formula := .atom .quantumRateCalculation
      role := .intermediate
      sources :=
        [source "pp. 882-883 and footnote 10, p. 884"
          "quantum rate evaluation at the selected angles"
          .directStatement] },
    { id := .twoOrientations
      formula := .atom .selectedAnglesUseTwoOrientations
      role := .mainConclusion
      sources :=
        [source "p. 883"
          "the four inequality arguments use only 22.5- and 67.5-degree relative orientations"
          .directStatement] },
    { id := .quantumViolation
      formula := .atom .quantumRatesViolateEq2b
      role := .mainConclusion
      sources :=
        [source "pp. 882-883"
          "quantum counting rates violate inequality (2b)"
          .directStatement] },

    { id := .minimumTransmission
      formula := .atom .negligibleMinimumTransmission
      role := .setupPremise
      sources :=
        [source "p. 883"
          "calcite minimum transmission taken negligible"
          .directStatement] },
    { id := .equalEfficiencies
      formula := .atom .equalMaximumEfficiencies
      role := .setupPremise
      sources :=
        [source "p. 883"
          "equal maximum polarizer efficiencies used for the apparatus estimate"
          .directStatement] },
    { id := .designCriterion
      formula := .atom .paperDesignCriterionEq4
      role := .setupPremise
      sources :=
        [source "p. 883"
          "sqrt(2) F_j(theta)+1 greater than 2/epsilon_M, equation (4)"
          .directStatement] },
    { id := .apparatusCalculation
      formula := .atom .apparatusDesignCalculation
      role := .intermediate
      sources :=
        [source "p. 883"
          "monotonic acceptance-factor and efficiency analysis"
          .reconstructedStep] },
    { id := .criterionSatisfied
      formula := .atom .apparatusCriterionSatisfied
      role := .mainConclusion
      sources :=
        [source "p. 883"
          "equation (4) is the essential decisive-design requirement"
          .directStatement] },
    { id := .calciteFeasible
      formula := .atom .uncoatedCalciteFeasible
      role := .mainConclusion
      sources :=
        [source "p. 883"
          "uncoated calcite at efficiency 0.92 permits the experiment"
          .directStatement] },
    { id := .coatingImprovement
      formula := .atom .coatingImprovesAcceptanceAndRate
      role := .mainConclusion
      sources :=
        [source "p. 883"
          "antireflection coating at efficiency 0.95 permits larger acceptance and rate"
          .directStatement] },

    { id := .decisiveCalculation
      formula := .atom .decisiveExperimentCalculation
      role := .intermediate
      sources :=
        [source "pp. 880-883"
          "combine the local rate bound, quantum violation, detector bridge, and apparatus criterion"
          .reconstructedStep] },
    { id := .discrimination
      formula := .atom .experimentDiscriminatesPredictions
      role := .mainConclusion
      sources :=
        [source "abstract and pp. 880-883"
          "the proposed extension provides a decisive conditional test"
          .directStatement] } ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .stateGeneralizedSetup
      premises := []
      conclusion := .setup
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateImperfectReference
      premises := []
      conclusion := .imperfectReference
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateGeneralizedCalculation
      premises := []
      conclusion := .generalizedCalculation
      inference := .introduce
      justification := .paperDerivation },
    { id := .deriveEquation1a
      premises := [.setup, .imperfectReference, .generalizedCalculation]
      conclusion := .equation1a
      inference := .computation
      justification := .paperDerivation },
    { id := .stateDifferenceCorrelation
      premises := []
      conclusion := .differenceCorrelation
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveEquation1b
      premises := [.equation1a, .differenceCorrelation]
      conclusion := .equation1b
      inference := .reduction
      justification := .logicalRule },

    { id := .stateDetectorBridge
      premises := []
      conclusion := .detectorBridge
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .statePositiveReferenceRate
      premises := []
      conclusion := .positiveReferenceRate
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateCountingCalculation
      premises := []
      conclusion := .countingCalculation
      inference := .introduce
      justification := .paperDerivation },
    { id := .deriveRateIdentity
      premises :=
        [.detectorBridge, .positiveReferenceRate, .countingCalculation]
      conclusion := .rateIdentity
      inference := .transport
      justification := .paperDerivation },
    { id := .stateSelectedSingleRates
      premises := []
      conclusion := .selectedSingleRates
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveEquation2a
      premises :=
        [.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates]
      conclusion := .equation2a
      inference := .transport
      justification := .paperDerivation },
    { id := .stateDifferenceRates
      premises := []
      conclusion := .differenceRates
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .deriveEquation2b
      premises := [.equation2a, .differenceRates]
      conclusion := .equation2b
      inference := .reduction
      justification := .logicalRule },

    { id := .stateCalibrationDistribution
      premises := []
      conclusion := .calibrationDistribution
      inference := .introduce
      justification := .authorExpectation },
    { id := .stateCaveatCalculation
      premises := []
      conclusion := .caveatCalculation
      inference := .introduce
      justification := .interpretiveInference },
    { id := .deriveBridgeNotEstablished
      premises :=
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
      conclusion := .bridgeNotEstablished
      inference := .interpretation
      justification := .interpretiveInference },
    { id := .derivePathologicalDetector
      premises :=
        [.detectorBridge, .calibrationDistribution, .caveatCalculation]
      conclusion := .pathologicalDetector
      inference := .interpretation
      justification := .interpretiveInference },

    { id := .stateWsSetup
      premises := []
      conclusion := .wsSetup
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateWsCalculation
      premises := []
      conclusion := .wsCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveWsNoPartitionViolation
      premises := [.wsSetup, .wsCalculation]
      conclusion := .wsNoPartitionViolation
      inference := .computation
      justification := .deferredCalculation },
    { id := .deriveWsInsufficient
      premises := [.wsSetup, .wsCalculation]
      conclusion := .wsInsufficient
      inference := .interpretation
      justification := .interpretiveInference },

    { id := .stateKcSetup
      premises := []
      conclusion := .kcSetup
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateKcCalculation
      premises := []
      conclusion := .kcCalculation
      inference := .introduce
      justification := .paperDerivation },
    { id := .deriveKcApplicable
      premises := [.equation2b, .kcSetup, .kcCalculation]
      conclusion := .kcApplicable
      inference := .transport
      justification := .paperDerivation },
    { id := .deriveKcInsufficient
      premises := [.equation2b, .kcSetup, .kcCalculation]
      conclusion := .kcInsufficient
      inference := .interpretation
      justification := .interpretiveInference },

    { id := .stateCascade
      premises := []
      conclusion := .cascade
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateQuantumFormula
      premises := []
      conclusion := .quantumFormula
      inference := .introduce
      justification := .importedResult },
    { id := .stateOptimalAngles
      premises := []
      conclusion := .optimalAngles
      inference := .introduce
      justification := .paperDerivation },
    { id := .stateQuantumCalculation
      premises := []
      conclusion := .quantumCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveEquationThreeQuantumRateFormula
      premises :=
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
      conclusion := .equationThreeFormula
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveTwoOrientations
      premises :=
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
      conclusion := .twoOrientations
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveQuantumViolation
      premises :=
        [.cascade, .quantumFormula, .optimalAngles, .quantumCalculation]
      conclusion := .quantumViolation
      inference := .computation
      justification := .deferredCalculation },

    { id := .stateMinimumTransmission
      premises := []
      conclusion := .minimumTransmission
      inference := .introduce
      justification := .controlledApproximation },
    { id := .stateEqualEfficiencies
      premises := []
      conclusion := .equalEfficiencies
      inference := .introduce
      justification := .controlledApproximation },
    { id := .stateDesignCriterion
      premises := []
      conclusion := .designCriterion
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateApparatusCalculation
      premises := []
      conclusion := .apparatusCalculation
      inference := .introduce
      justification := .paperDerivation },
    { id := .deriveCriterionSatisfied
      premises :=
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
      conclusion := .criterionSatisfied
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveCalciteFeasible
      premises :=
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
      conclusion := .calciteFeasible
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveCoatingImprovement
      premises :=
        [.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation]
      conclusion := .coatingImprovement
      inference := .computation
      justification := .paperDerivation },

    { id := .stateDecisiveCalculation
      premises := []
      conclusion := .decisiveCalculation
      inference := .introduce
      justification := .paperDerivation },
    { id := .deriveDiscrimination
      premises :=
        [.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation]
      conclusion := .discrimination
      inference := .logicalComposition
      justification := .paperDerivation } ]

def stepSources : StepId → List SourceRef
  | .stateGeneralizedSetup =>
      [source "p. 881" "state the realizable local hidden-variable setup"
        .reconstructedStep]
  | .stateImperfectReference =>
      [source "p. 881" "replace perfect correlation by P(b',b)=1-delta"
        .reconstructedStep]
  | .stateGeneralizedCalculation =>
      [source "p. 881" "supply the hidden-state partition calculation"
        .reconstructedStep]
  | .deriveEquation1a =>
      [source "p. 881" "derive equation (1a)" .reconstructedStep]
  | .stateDifferenceCorrelation =>
      [source "p. 881" "specialize to relative apparatus differences"
        .reconstructedStep]
  | .deriveEquation1b =>
      [source "p. 881" "rewrite equation (1a) as equation (1b)"
        .reconstructedStep]
  | .stateDetectorBridge =>
      [source "pp. 881-882" "state the additional detector and flux assumptions"
        .reconstructedStep]
  | .statePositiveReferenceRate =>
      [source "pp. 881-882" "use the both-polarizers-removed rate as denominator"
        .reconstructedStep]
  | .stateCountingCalculation =>
      [source "pp. 881-882" "supply the emergence-probability bookkeeping"
        .reconstructedStep]
  | .deriveRateIdentity =>
      [source "p. 882" "derive the correlation-rate identity"
        .reconstructedStep]
  | .stateSelectedSingleRates =>
      [source "p. 882, paragraph preceding (2a)"
        "assume the selected single-polarizer rates are experimentally found constant"
        .normalizedStatement]
  | .deriveEquation2a =>
      [source "p. 882" "derive counting inequality (2a)"
        .reconstructedStep]
  | .stateDifferenceRates =>
      [source "p. 882" "specialize rates to relative orientations"
        .reconstructedStep]
  | .deriveEquation2b =>
      [source "p. 882" "derive counting inequality (2b)"
        .reconstructedStep]
  | .stateCalibrationDistribution =>
      [source "footnote 8, pp. 883-884"
        "record the expected hidden-distribution mismatch"
        .directStatement]
  | .stateCaveatCalculation =>
      [source "footnote 8, pp. 883-884"
        "supply the detector-loophole interpretation"
        .reconstructedStep]
  | .deriveBridgeNotEstablished =>
      [source "footnote 8, p. 883"
        "retain the challengeability of the detector assumption"
        .reconstructedStep]
  | .derivePathologicalDetector =>
      [source "footnote 8, p. 884"
        "retain the pathological-detector qualification"
        .reconstructedStep]
  | .stateWsSetup =>
      [source "p. 882" "state the Wu-Shaknov apparatus limitations"
        .reconstructedStep]
  | .stateWsCalculation =>
      [source "p. 882 and footnote 9, p. 884"
        "supply the scattering-distribution partition calculation"
        .reconstructedStep]
  | .deriveWsNoPartitionViolation =>
      [source "p. 882" "exclude every binary partition violation"
        .reconstructedStep]
  | .deriveWsInsufficient =>
      [source "p. 882" "classify Wu-Shaknov as nondecisive"
        .reconstructedStep]
  | .stateKcSetup =>
      [source "p. 882" "state the Kocher-Commins apparatus and sampled angles"
        .reconstructedStep]
  | .stateKcCalculation =>
      [source "p. 882" "supply the Kocher-Commins applicability assessment"
        .reconstructedStep]
  | .deriveKcApplicable =>
      [source "p. 882" "apply equation (2b) to Kocher-Commins"
        .reconstructedStep]
  | .deriveKcInsufficient =>
      [source "p. 882" "infer that the data cannot test equation (2b)"
        .reconstructedStep]
  | .stateCascade =>
      [source "pp. 882-883" "select either electric-dipole cascade"
        .reconstructedStep]
  | .stateQuantumFormula =>
      [source "pp. 882-883" "state the quantum counting-rate formulas"
        .reconstructedStep]
  | .stateOptimalAngles =>
      [source "p. 883" "state the greatest-violation angles"
        .reconstructedStep]
  | .stateQuantumCalculation =>
      [source "pp. 882-883" "supply the finite-acceptance quantum evaluation"
        .reconstructedStep]
  | .deriveEquationThreeQuantumRateFormula =>
      [source "pp. 882-883"
        "project equation (3), F1, F2, and G1-G3 from the quantum evaluation"
        .reconstructedStep]
  | .deriveTwoOrientations =>
      [source "p. 883" "reduce the four arguments to two orientations"
        .reconstructedStep]
  | .deriveQuantumViolation =>
      [source "pp. 882-883" "derive quantum violation of equation (2b)"
        .reconstructedStep]
  | .stateMinimumTransmission =>
      [source "p. 883" "take calcite minimum transmission negligible"
        .reconstructedStep]
  | .stateEqualEfficiencies =>
      [source "p. 883" "identify the two maximum efficiencies"
        .reconstructedStep]
  | .stateDesignCriterion =>
      [source "p. 883" "state equation (4)" .reconstructedStep]
  | .stateApparatusCalculation =>
      [source "p. 883" "supply the acceptance and efficiency analysis"
        .reconstructedStep]
  | .deriveCriterionSatisfied =>
      [source "p. 883" "identify equation (4) as the design requirement"
        .reconstructedStep]
  | .deriveCalciteFeasible =>
      [source "p. 883" "evaluate uncoated calcite feasibility"
        .reconstructedStep]
  | .deriveCoatingImprovement =>
      [source "p. 883" "evaluate the coated-polarizer improvement"
        .reconstructedStep]
  | .stateDecisiveCalculation =>
      [source "pp. 880-883" "state the final comparison calculation"
        .reconstructedStep]
  | .deriveDiscrimination =>
      [source "abstract and pp. 880-883"
        "derive the conditional decisive-test conclusion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | generalizedBell
  | countingRateTranslation
  | detectorCaveat
  | wuShaknovAssessment
  | kocherComminsAssessment
  | quantumRatePrediction
  | apparatusDesign
  | decisiveExperiment
deriving DecidableEq, Repr

inductive RouteKind where
  | imperfectCorrelationNoGo
  | emergenceToDetectionTranslation
  | detectorAssumptionQualification
  | priorComptonExperiment
  | priorOpticalExperiment
  | quantumCascadeCalculation
  | finiteAcceptanceDesign
  | conditionalExperimentalDiscrimination
deriving DecidableEq, Repr

def generalizedBellRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalizedBell
    kind := .imperfectCorrelationNoGo
    dependsOn := []
    steps :=
      [.stateGeneralizedSetup, .stateImperfectReference,
        .stateGeneralizedCalculation, .deriveEquation1a,
        .stateDifferenceCorrelation, .deriveEquation1b]
    outputs := [.equation1a, .equation1b] }

def countingRateTranslationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .countingRateTranslation
    kind := .emergenceToDetectionTranslation
    dependsOn := [.generalizedBell]
    steps :=
      [.stateDetectorBridge, .statePositiveReferenceRate,
        .stateCountingCalculation, .deriveRateIdentity,
        .stateSelectedSingleRates, .deriveEquation2a, .stateDifferenceRates, .deriveEquation2b]
    outputs := [.detectorBridge, .rateIdentity, .equation2a, .equation2b] }

def detectorCaveatRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .detectorCaveat
    kind := .detectorAssumptionQualification
    dependsOn := [.countingRateTranslation]
    steps :=
      [.stateCalibrationDistribution, .stateCaveatCalculation,
        .deriveBridgeNotEstablished, .derivePathologicalDetector]
    outputs := [.bridgeNotEstablished, .pathologicalDetector] }

def wuShaknovAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .wuShaknovAssessment
    kind := .priorComptonExperiment
    dependsOn := []
    steps :=
      [.stateWsSetup, .stateWsCalculation,
        .deriveWsNoPartitionViolation, .deriveWsInsufficient]
    outputs := [.wsNoPartitionViolation, .wsInsufficient] }

def kocherComminsAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .kocherComminsAssessment
    kind := .priorOpticalExperiment
    dependsOn := [.countingRateTranslation]
    steps :=
      [.stateKcSetup, .stateKcCalculation,
        .deriveKcApplicable, .deriveKcInsufficient]
    outputs := [.kcApplicable, .kcInsufficient] }

def quantumRatePredictionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantumRatePrediction
    kind := .quantumCascadeCalculation
    dependsOn := []
    steps :=
      [.stateCascade, .stateQuantumFormula, .stateOptimalAngles,
        .stateQuantumCalculation, .deriveEquationThreeQuantumRateFormula,
        .deriveTwoOrientations,
        .deriveQuantumViolation]
    outputs := [.quantumFormula, .equationThreeFormula, .optimalAngles,
      .twoOrientations, .quantumViolation] }

def apparatusDesignRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .apparatusDesign
    kind := .finiteAcceptanceDesign
    dependsOn := [.quantumRatePrediction]
    steps :=
      [.stateMinimumTransmission, .stateEqualEfficiencies,
        .stateDesignCriterion, .stateApparatusCalculation,
        .deriveCriterionSatisfied, .deriveCalciteFeasible,
        .deriveCoatingImprovement]
    outputs :=
      [.criterionSatisfied, .calciteFeasible, .coatingImprovement] }

def decisiveExperimentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .decisiveExperiment
    kind := .conditionalExperimentalDiscrimination
    dependsOn :=
      [.countingRateTranslation, .quantumRatePrediction, .apparatusDesign]
    steps := [.stateDecisiveCalculation, .deriveDiscrimination]
    outputs := [.discrimination] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [generalizedBellRoute, countingRateTranslationRoute, detectorCaveatRoute,
    wuShaknovAssessmentRoute, kocherComminsAssessmentRoute,
    quantumRatePredictionRoute, apparatusDesignRoute,
    decisiveExperimentRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Clauser-Horne-Shimony-Holt realizable Bell experiment (1969)"
    sources :=
      [originalPaper "complete original article, pp. 880-884"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .discrimination }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    generalizedBellRoute.dependsOn = [] ∧
      countingRateTranslationRoute.dependsOn = [.generalizedBell] ∧
      detectorCaveatRoute.dependsOn = [.countingRateTranslation] ∧
      wuShaknovAssessmentRoute.dependsOn = [] ∧
      kocherComminsAssessmentRoute.dependsOn =
        [.countingRateTranslation] ∧
      quantumRatePredictionRoute.dependsOn = [] ∧
      apparatusDesignRoute.dependsOn = [.quantumRatePrediction] ∧
      decisiveExperimentRoute.dependsOn =
        [.countingRateTranslation, .quantumRatePrediction,
          .apparatusDesign] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateGeneralizedSetup = some ([], .setup) ∧
      argument.stepRule? .stateImperfectReference =
        some ([], .imperfectReference) ∧
      argument.stepRule? .stateGeneralizedCalculation =
        some ([], .generalizedCalculation) ∧
      argument.stepRule? .stateDifferenceCorrelation =
        some ([], .differenceCorrelation) ∧
      argument.stepRule? .stateDetectorBridge =
        some ([], .detectorBridge) ∧
      argument.stepRule? .statePositiveReferenceRate =
        some ([], .positiveReferenceRate) ∧
      argument.stepRule? .stateCountingCalculation =
        some ([], .countingCalculation) ∧
      argument.stepRule? .stateSelectedSingleRates =
        some ([], .selectedSingleRates) ∧
      argument.stepRule? .stateDifferenceRates =
        some ([], .differenceRates) ∧
      argument.stepRule? .stateCalibrationDistribution =
        some ([], .calibrationDistribution) ∧
      argument.stepRule? .stateCaveatCalculation =
        some ([], .caveatCalculation) ∧
      argument.stepRule? .stateWsSetup = some ([], .wsSetup) ∧
      argument.stepRule? .stateWsCalculation =
        some ([], .wsCalculation) ∧
      argument.stepRule? .stateKcSetup = some ([], .kcSetup) ∧
      argument.stepRule? .stateKcCalculation =
        some ([], .kcCalculation) ∧
      argument.stepRule? .stateCascade = some ([], .cascade) ∧
      argument.stepRule? .stateQuantumFormula =
        some ([], .quantumFormula) ∧
      argument.stepRule? .stateOptimalAngles =
        some ([], .optimalAngles) ∧
      argument.stepRule? .stateQuantumCalculation =
        some ([], .quantumCalculation) ∧
      argument.stepRule? .stateMinimumTransmission =
        some ([], .minimumTransmission) ∧
      argument.stepRule? .stateEqualEfficiencies =
        some ([], .equalEfficiencies) ∧
      argument.stepRule? .stateDesignCriterion =
        some ([], .designCriterion) ∧
      argument.stepRule? .stateApparatusCalculation =
        some ([], .apparatusCalculation) ∧
      argument.stepRule? .stateDecisiveCalculation =
        some ([], .decisiveCalculation) := by
  repeat' constructor

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveEquation1a =
        some ([.setup, .imperfectReference, .generalizedCalculation],
          .equation1a) ∧
      argument.stepRule? .deriveEquation1b =
        some ([.equation1a, .differenceCorrelation], .equation1b) ∧
      argument.stepRule? .deriveRateIdentity =
        some ([.detectorBridge, .positiveReferenceRate,
          .countingCalculation], .rateIdentity) ∧
      argument.stepRule? .deriveEquation2a =
        some ([.equation1a, .detectorBridge, .positiveReferenceRate,
          .countingCalculation, .selectedSingleRates], .equation2a) ∧
      argument.stepRule? .deriveEquation2b =
        some ([.equation2a, .differenceRates], .equation2b) ∧
      argument.stepRule? .deriveBridgeNotEstablished =
        some ([.detectorBridge, .calibrationDistribution,
          .caveatCalculation], .bridgeNotEstablished) ∧
      argument.stepRule? .derivePathologicalDetector =
        some ([.detectorBridge, .calibrationDistribution,
          .caveatCalculation], .pathologicalDetector) ∧
      argument.stepRule? .deriveWsNoPartitionViolation =
        some ([.wsSetup, .wsCalculation], .wsNoPartitionViolation) ∧
      argument.stepRule? .deriveWsInsufficient =
        some ([.wsSetup, .wsCalculation], .wsInsufficient) ∧
      argument.stepRule? .deriveKcApplicable =
        some ([.equation2b, .kcSetup, .kcCalculation], .kcApplicable) ∧
      argument.stepRule? .deriveKcInsufficient =
        some ([.equation2b, .kcSetup, .kcCalculation], .kcInsufficient) ∧
      argument.stepRule? .deriveEquationThreeQuantumRateFormula =
        some ([.cascade, .quantumFormula, .optimalAngles,
          .quantumCalculation], .equationThreeFormula) ∧
      argument.stepRule? .deriveTwoOrientations =
        some ([.cascade, .quantumFormula, .optimalAngles,
          .quantumCalculation], .twoOrientations) ∧
      argument.stepRule? .deriveQuantumViolation =
        some ([.cascade, .quantumFormula, .optimalAngles,
          .quantumCalculation], .quantumViolation) ∧
      argument.stepRule? .deriveCriterionSatisfied =
        some ([.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation],
          .criterionSatisfied) ∧
      argument.stepRule? .deriveCalciteFeasible =
        some ([.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation],
          .calciteFeasible) ∧
      argument.stepRule? .deriveCoatingImprovement =
        some ([.quantumFormula, .equationThreeFormula, .optimalAngles,
          .minimumTransmission, .equalEfficiencies, .designCriterion,
          .apparatusCalculation],
          .coatingImprovement) ∧
      argument.stepRule? .deriveDiscrimination =
        some ([.detectorBridge, .equation2b, .quantumViolation,
          .criterionSatisfied, .decisiveCalculation],
          .discrimination) := by
  repeat' constructor

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .equation2b .deriveEquation1a ∧
      argument.ClaimReliesOnStep
        .bridgeNotEstablished .stateDetectorBridge ∧
      argument.ClaimReliesOnStep .kcApplicable .deriveEquation2b ∧
      argument.ClaimReliesOnStep
        .criterionSatisfied .stateQuantumFormula ∧
      argument.ClaimReliesOnStep
        .criterionSatisfied .deriveEquationThreeQuantumRateFormula ∧
      argument.ClaimReliesOnStep .discrimination .deriveEquation2b ∧
      argument.ClaimReliesOnStep
        .discrimination .deriveQuantumViolation ∧
      argument.ClaimReliesOnStep
        .discrimination .deriveCriterionSatisfied := by
  native_decide

theorem counting_rate_bound_depends_on_detector_bridge :
    argument.ClaimReliesOnStep
        .equation2b .stateDetectorBridge := by
  decide

theorem quantum_violation_retains_deferred_calculation :
    argument.ClaimReliesOnJustification
        .quantumViolation .deferredCalculation := by
  decide

theorem decisive_conclusion_depends_on_local_bound_quantum_violation_and_design :
    argument.ClaimReliesOnStep
        .discrimination .deriveEquation2b ∧
      argument.ClaimReliesOnStep
        .discrimination .deriveQuantumViolation ∧
      argument.ClaimReliesOnStep
        .discrimination .deriveCriterionSatisfied := by
  decide

theorem detector_caveat_remains_separate_from_quantum_rate_calculation :
    ¬argument.ClaimReliesOnStep
        .quantumViolation .deriveBridgeNotEstablished := by
  decide

end PhysicsLogic.Papers.CHSH1969
