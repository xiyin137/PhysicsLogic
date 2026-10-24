import PhysicsLogic.Logic.Route

/-!
# Casimir 1945 Source Map

This auxiliary module records provenance, paper order, and epistemic status.
The proposition-valued physics is in `PhysicsLogic.Papers.Casimir1945`.

The p. 344 correlation anchors are realized by stationary ensemble integrals
and parity-sensitive microscopic field reversal. The pp. 344-345 coefficient
anchors retain the finite-lag moment consequence of equation (15), at both
paired fields, rather than an instantaneous derivative. Exact moments and
controlled errors are separate contracts. The Gaussian oscillator controls
are constructed semantic tests, not additional claims attributed to Casimir.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Casimir1945

open PhysicsLogic.Logic

inductive Atom where
  | fluctuationStatisticsSetup
  | fluctuationStatisticsCalculation
  | fluctuationStatisticsResult
  | selectedParityCalculation
  | correlationReversalConditions
  | correlationReversalSetup
  | correlationParityCalculation
  | correlationReversalResult
  | regressionScopeSetup
  | regressionHypothesis
  | regressionIndependenceAssessment
  | regressionScopeResult
  | sharedZeroFieldSetup
  | sharedMagneticFieldSetup
  | sharedZeroCoefficientCalculation
  | sharedMagneticCoefficientCalculation
  | generalReciprocityResult
  | selectedEqualParityReciprocity
  | selectedOppositeParityAntisymmetry
  | thermomolecularSetup
  | thermomolecularCalculation
  | pseudoThermostaticAssessment
  | thermomolecularResult
  | heatCurrentRepresentationSetup
  | divergenceEquivalenceBridge
  | heatCurrentAmbiguityCalculation
  | heatCurrentConvention
  | heatCurrentConventionCalculation
  | heatCurrentRepresentationResult
  | electricalFourPoleSetup
  | selectedFourPoleCalculation
  | everyFourPoleReciprocal
  | oneFourPoleInsufficient
  | allFourPoleTensorCalculation
  | zeroFieldReversalInvariant
  | magneticResistanceRelation
  | magneticResistanceCalculation
  | electricalFourPoleResult
deriving DecidableEq, Repr

inductive ClaimId where
  | statisticsSetup
  | statisticsCalculation
  | statisticsResult
  | parityCalculation
  | correlationConditions
  | correlationSetup
  | correlationCalculation
  | correlationResult
  | regressionSetup
  | regressionHypothesis
  | regressionAssessment
  | regressionResult
  | zeroSetup
  | magneticSetup
  | zeroCoefficient
  | magneticCoefficient
  | generalReciprocity
  | equalParityReciprocity
  | oppositeParityAntisymmetry
  | thermomolecularSetup
  | thermomolecularCalculation
  | pseudoThermostaticAssessment
  | thermomolecularResult
  | heatCurrentSetup
  | divergenceBridge
  | heatAmbiguityCalculation
  | heatConvention
  | heatConventionCalculation
  | heatCurrentResult
  | electricalSetup
  | selectedFourPoleCalculation
  | allFourPoles
  | oneFourPoleInsufficient
  | tensorCalculation
  | zeroFieldInvariant
  | magneticRelation
  | magneticCalculation
  | electricalResult
deriving DecidableEq, Repr

inductive StepId where
  | stateStatisticsSetup
  | supplyStatisticsCalculation
  | deriveStatisticsResult
  | supplyParityCalculation
  | stateCorrelationConditions
  | stateCorrelationSetup
  | supplyCorrelationCalculation
  | deriveCorrelationResult
  | stateRegressionSetup
  | stateRegressionHypothesis
  | stateRegressionAssessment
  | deriveRegressionResult
  | stateZeroSetup
  | stateMagneticSetup
  | supplyZeroCoefficient
  | supplyMagneticCoefficient
  | deriveGeneralReciprocity
  | deriveEqualParityReciprocity
  | deriveOppositeParityAntisymmetry
  | stateThermomolecularSetup
  | supplyThermomolecularCalculation
  | statePseudoThermostaticAssessment
  | deriveThermomolecularResult
  | stateHeatCurrentSetup
  | stateDivergenceBridge
  | supplyHeatAmbiguityCalculation
  | stateHeatConvention
  | supplyHeatConventionCalculation
  | deriveHeatCurrentResult
  | stateElectricalSetup
  | supplySelectedFourPoleCalculation
  | stateAllFourPoles
  | stateOneFourPoleInsufficient
  | supplyTensorCalculation
  | stateZeroFieldInvariant
  | stateMagneticRelation
  | supplyMagneticCalculation
  | deriveElectricalResult
deriving DecidableEq, Repr

inductive RouteId where
  | fluctuationStatistics
  | correlationParity
  | regressionScope
  | reciprocalTransport
  | thermomolecularPressure
  | heatCurrentRepresentation
  | electricalFourPoles
deriving DecidableEq, Repr

inductive RouteKind where
  | equilibriumFluctuationStatistics
  | paritySensitiveMicroscopicReversal
  | independentRegressionHypothesis
  | fieldReversedReciprocity
  | pseudoThermostaticQualification
  | currentRepresentativeAmbiguity
  | fourPoleAndHallConsequences
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. B. G. Casimir, On Onsager's Principle of Microscopic Reversibility, Reviews of Modern Physics 17 (1945) 343-350"
    locator :=
      "Reviews of Modern Physics p. " ++ toString page ++ ": " ++
        description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .statisticsSetup .fluctuationStatisticsSetup .setupPremise
      [originalPaper 343
        "an adiabatically insulated system is expanded quadratically around equilibrium"],
    paperClaim .statisticsCalculation .fluctuationStatisticsCalculation
      .intermediate
      [originalPaper 343
        "equations (1)-(6) derive the Gaussian distribution and conjugate covariance"
        .reconstructedStep,
       originalPaper 343
        "Delta S=-(1/2)(2 a_1^2+4 a_2^2) and W/W_0=exp(Delta S/k)"
        .reconstructedStep,
       originalPaper 343
        "<a_1^2>=k/2, <a_2^2>=k/4, and <y_i a_j>=k delta_ij"
        .reconstructedStep],
    paperClaim .statisticsResult .fluctuationStatisticsResult
      .intermediate
      [originalPaper 343
        "quadratic entropy yields Gaussian equilibrium fluctuations and normalized conjugate covariance"],

    paperClaim .parityCalculation .selectedParityCalculation .intermediate
      [originalPaper 344
        "microscopic variables are classified as even or odd under velocity reversal, giving selected even-even, odd-odd, and literally distinct even-odd coefficient pairs"],
    paperClaim .correlationConditions .correlationReversalConditions
      .setupPremise
      [originalPaper 344
        "zero field is fixed by reversal, while zero-field and magnetic-field microscopic reversal are each paired with their admissible reversed-field descriptions"],
    paperClaim .correlationSetup .correlationReversalSetup .intermediate
      [originalPaper 344
        "equilibrium statistics, microscopic reversibility, parity, and field reversal define the correlation problem"],
    paperClaim .correlationCalculation .correlationParityCalculation
      .intermediate
      [originalPaper 344
        "equations (8), (10), (12), and (8 prime) give parity- and field-reversed correlations"
        .reconstructedStep],
    paperClaim .correlationResult .correlationReversalResult .intermediate
      [originalPaper 344
        "equal-parity correlations are symmetric while opposite-parity correlations change sign"],

    paperClaim .regressionSetup .regressionScopeSetup .setupPremise
      [originalPaper 344
        "the macroscopic law is applied only after a microscopic lag and before appreciable relaxation",
       originalPaper 344
        "tau_micro < tau < T_macro"
        .normalizedStatement],
    paperClaim .regressionHypothesis .regressionHypothesis .setupPremise
      [originalPaper 344
        "equation (15) assumes that ensemble-average fluctuations obey the macroscopic linear equations"],
    paperClaim .regressionAssessment .regressionIndependenceAssessment
      .intermediate
      [originalPaper 344
        "the regression assumption is explicitly called a new hypothesis not rigorously implied by reversibility"],
    paperClaim .regressionResult .regressionScopeResult .mainConclusion
      [originalPaper 344
        "instantaneous differentiation is excluded and the regression law is restricted to an intermediate time interval",
       originalPaper 344
        "instantaneous mean derivative zero does not eliminate finite-time regression"
        .reconstructedStep],

    paperClaim .zeroSetup .sharedZeroFieldSetup .setupPremise
      [originalPaper 344
        "ordinary reversal applies in the zero-field near-equilibrium case to the selected distinct even-odd coefficient pair"
        .normalizedStatement],
    paperClaim .magneticSetup .sharedMagneticFieldSetup .setupPremise
      [originalPaper 344
        "magnetic reversal accompanies velocity reversal for the selected distinct even-odd coefficient pair"
        .normalizedStatement],
    paperClaim .zeroCoefficient .sharedZeroCoefficientCalculation
      .intermediate
      [originalPaper 345
        "equations (13)-(17) identify the zero-field reciprocal coefficients"
        .reconstructedStep],
    paperClaim .magneticCoefficient .sharedMagneticCoefficientCalculation
      .intermediate
      [originalPaper 345
        "equation (18 prime) extends coefficient reciprocity to reversed magnetic field"
        .reconstructedStep],
    paperClaim .generalReciprocity .generalReciprocityResult
      .mainConclusion
      [originalPaper 345
        "equations (18a)-(18c) and (18 prime) retain the selected even-even, odd-odd, and mixed-parity coefficient equalities under zero-field and magnetic-field reversal"],
    paperClaim .equalParityReciprocity
      .selectedEqualParityReciprocity .mainConclusion
      [originalPaper 345
        "equation (18a) and its (18 prime) continuation give ordinary reciprocity for the selected even-even pair"],
    paperClaim .oppositeParityAntisymmetry
      .selectedOppositeParityAntisymmetry .mainConclusion
      [originalPaper 345
        "equation (18c) and its (18 prime) continuation give antisymmetric coefficients for the selected mixed-parity pair"],

    paperClaim .thermomolecularSetup .thermomolecularSetup .setupPremise
      [originalPaper 345
        "number and energy transport through a small aperture are linearized near equilibrium"],
    paperClaim .thermomolecularCalculation .thermomolecularCalculation
      .intermediate
      [originalPaper 345
        "the reciprocal coefficient relation and molecular energy calculation yield the stationary pressure law"
        .reconstructedStep,
       originalPaper 345
        "Q_small=(C_v+R/2)T and Q_large=(C_v+R)T"
        .reconstructedStep,
       originalPaper 346
        "Knudsen p^2/T is constant"
        .reconstructedStep],
    paperClaim .pseudoThermostaticAssessment
      .pseudoThermostaticAssessment .intermediate
      [originalPaper 346
        "the virtual entropy argument cannot be justified by thermodynamics"],
    paperClaim .thermomolecularResult .thermomolecularResult
      .mainConclusion
      [originalPaper 346
        "microscopic reciprocity explains the success of pseudo-thermostatic reasoning without making it thermodynamic"],

    paperClaim .heatCurrentSetup .heatCurrentRepresentationSetup
      .setupPremise
      [originalPaper 346
        "only the divergence of the heat current has direct macroscopic meaning"],
    paperClaim .divergenceBridge .divergenceEquivalenceBridge
      .setupPremise
      [originalPaper 347
        "currents differing by an admissible divergence-free contribution have the same physical consequences"
        .normalizedStatement],
    paperClaim .heatAmbiguityCalculation
      .heatCurrentAmbiguityCalculation .intermediate
      [originalPaper 347
        "equation (18) permits an independent antisymmetric tensor addition with zero column divergences"
        .reconstructedStep,
       originalPaper 348
        "reciprocity of the bulk kernel against arbitrary test functions forces zero column divergences of the antisymmetric tensor part"
        .reconstructedStep],
    paperClaim .heatConvention .heatCurrentConvention .setupPremise
      [originalPaper 348
        "the coefficient is required to vanish in vacuum and not depend on sample shape"],
    paperClaim .heatConventionCalculation
      .heatCurrentConventionCalculation .intermediate
      [originalPaper 348
        "the stated convention selects the symmetric part as representative without asserting symmetry of every original representative"
        .reconstructedStep],
    paperClaim .heatCurrentResult .heatCurrentRepresentationResult
      .mainConclusion
      [originalPaper 348
        "Onsager reciprocity alone does not eliminate the current-representative ambiguity"],

    paperClaim .electricalSetup .electricalFourPoleSetup .setupPremise
      [originalPaper 348
        "capacitors turn four-pole terminal currents into charge derivatives with conjugate voltages"],
    paperClaim .selectedFourPoleCalculation .selectedFourPoleCalculation
      .intermediate
      [originalPaper 349
        "the reciprocal relation holds for an arbitrary selected four-pole"
        .reconstructedStep],
    paperClaim .allFourPoles .everyFourPoleReciprocal .setupPremise
      [originalPaper 349
        "the four-pole reciprocity relation is required for all lead arrangements"],
    paperClaim .oneFourPoleInsufficient .oneFourPoleInsufficient
      .intermediate
      [originalPaper 350
        "one special reciprocal four-pole is explicitly insufficient for local tensor symmetry",
       originalPaper 350
        "one selected four-pole is insufficient for all-four-pole coverage"
        .reconstructedStep],
    paperClaim .tensorCalculation .allFourPoleTensorCalculation
      .intermediate
      [originalPaper 349
        "the full family of four-poles is integrated to obtain local resistance symmetry"
        .reconstructedStep],
    paperClaim .zeroFieldInvariant .zeroFieldReversalInvariant
      .setupPremise
      [originalPaper 349
        "ordinary reversal leaves zero magnetic field fixed"
        .normalizedStatement],
    paperClaim .magneticRelation .magneticResistanceRelation
      .intermediate
      [originalPaper 350
        "the resistance relation is R_ik(H) equals R_ki(-H)"
        .normalizedStatement,
       originalPaper 350
        "R_12(+H)=R_21(-H)"
        .normalizedStatement],
    paperClaim .magneticCalculation .magneticResistanceCalculation
      .intermediate
      [originalPaper 350
        "the field-reversed relation separates the even symmetric tensor and odd Hall response"
        .reconstructedStep,
       originalPaper 350
        "field-even symmetric resistance and nonzero field-odd Hall response"
        .reconstructedStep],
    paperClaim .electricalResult .electricalFourPoleResult
      .mainConclusion
      [originalPaper 350
        "all-four-pole reciprocity yields zero-field tensor symmetry and the magnetic Hall parity decomposition"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateStatisticsSetup, premises := [],
      conclusion := .statisticsSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStatisticsCalculation, premises := [],
      conclusion := .statisticsCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStatisticsResult,
      premises := [.statisticsSetup, .statisticsCalculation],
      conclusion := .statisticsResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyParityCalculation, premises := [],
      conclusion := .parityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateCorrelationConditions, premises := [],
      conclusion := .correlationConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCorrelationSetup,
      premises :=
        [.statisticsResult, .parityCalculation, .correlationConditions],
      conclusion := .correlationSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCorrelationCalculation, premises := [],
      conclusion := .correlationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCorrelationResult,
      premises := [.correlationSetup, .correlationCalculation],
      conclusion := .correlationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRegressionSetup, premises := [],
      conclusion := .regressionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateRegressionHypothesis, premises := [],
      conclusion := .regressionHypothesis, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateRegressionAssessment, premises := [],
      conclusion := .regressionAssessment,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveRegressionResult,
      premises := [.regressionSetup, .regressionHypothesis,
        .regressionAssessment],
      conclusion := .regressionResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateZeroSetup, premises := [],
      conclusion := .zeroSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMagneticSetup, premises := [],
      conclusion := .magneticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyZeroCoefficient, premises := [],
      conclusion := .zeroCoefficient, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyMagneticCoefficient, premises := [],
      conclusion := .magneticCoefficient, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGeneralReciprocity,
      premises := [.correlationResult, .regressionResult,
        .zeroSetup, .magneticSetup, .zeroCoefficient,
        .magneticCoefficient],
      conclusion := .generalReciprocity,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveEqualParityReciprocity,
      premises := [.generalReciprocity, .correlationResult],
      conclusion := .equalParityReciprocity,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveOppositeParityAntisymmetry,
      premises := [.generalReciprocity, .correlationResult],
      conclusion := .oppositeParityAntisymmetry,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateThermomolecularSetup, premises := [],
      conclusion := .thermomolecularSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyThermomolecularCalculation, premises := [],
      conclusion := .thermomolecularCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .statePseudoThermostaticAssessment, premises := [],
      conclusion := .pseudoThermostaticAssessment,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveThermomolecularResult,
      premises := [.thermomolecularSetup, .thermomolecularCalculation,
        .pseudoThermostaticAssessment],
      conclusion := .thermomolecularResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHeatCurrentSetup, premises := [],
      conclusion := .heatCurrentSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateDivergenceBridge, premises := [],
      conclusion := .divergenceBridge, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyHeatAmbiguityCalculation, premises := [],
      conclusion := .heatAmbiguityCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .stateHeatConvention, premises := [],
      conclusion := .heatConvention, inference := .introduce,
      justification := .interpretiveInference },
    { id := .supplyHeatConventionCalculation, premises := [],
      conclusion := .heatConventionCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHeatCurrentResult,
      premises := [.heatCurrentSetup, .divergenceBridge,
        .heatAmbiguityCalculation, .heatConvention,
        .heatConventionCalculation],
      conclusion := .heatCurrentResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateElectricalSetup, premises := [],
      conclusion := .electricalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySelectedFourPoleCalculation, premises := [],
      conclusion := .selectedFourPoleCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .stateAllFourPoles, premises := [],
      conclusion := .allFourPoles, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateOneFourPoleInsufficient, premises := [],
      conclusion := .oneFourPoleInsufficient,
      inference := .obstruction,
      justification := .paperDerivation },
    { id := .supplyTensorCalculation, premises := [],
      conclusion := .tensorCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateZeroFieldInvariant, premises := [],
      conclusion := .zeroFieldInvariant, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMagneticRelation, premises := [],
      conclusion := .magneticRelation, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyMagneticCalculation, premises := [],
      conclusion := .magneticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveElectricalResult,
      premises := [.electricalSetup, .selectedFourPoleCalculation,
        .allFourPoles, .oneFourPoleInsufficient, .tensorCalculation,
        .zeroFieldInvariant, .magneticRelation, .magneticCalculation],
      conclusion := .electricalResult,
      inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateStatisticsSetup =>
      [originalPaper 343 "declare the insulated equilibrium fluctuation setup"]
  | .supplyStatisticsCalculation =>
      [originalPaper 343 "calculate equations (1)-(6)" .reconstructedStep]
  | .deriveStatisticsResult =>
      [originalPaper 343 "read off Gaussian statistics and covariance"
        .reconstructedStep]
  | .supplyParityCalculation =>
      [originalPaper 344
        "select the variables and classify them under velocity reversal"]
  | .stateCorrelationConditions =>
      [originalPaper 344
        "state zero- and magnetic-field reversal conditions"]
  | .stateCorrelationSetup =>
      [originalPaper 344 "combine equilibrium statistics with microscopic reversal"]
  | .supplyCorrelationCalculation =>
      [originalPaper 344 "derive equations (8), (10), (12), and (8 prime)"
        .reconstructedStep]
  | .deriveCorrelationResult =>
      [originalPaper 344 "separate equal- and opposite-parity correlations"
        .reconstructedStep]
  | .stateRegressionSetup =>
      [originalPaper 344 "state the microscopic-lag and relaxation-time scope"]
  | .stateRegressionHypothesis =>
      [originalPaper 344 "introduce equation (15) as a new physical hypothesis"]
  | .stateRegressionAssessment =>
      [originalPaper 344 "deny a rigorous derivation from microscopic reversibility"]
  | .deriveRegressionResult =>
      [originalPaper 344 "retain the intermediate-time regression qualification"
        .reconstructedStep]
  | .stateZeroSetup =>
      [originalPaper 344 "specialize microscopic reversal to zero field"]
  | .stateMagneticSetup =>
      [originalPaper 344
        "select magnetic-field reversal together with velocity reversal"]
  | .supplyZeroCoefficient =>
      [originalPaper 345 "identify zero-field reciprocal coefficients"
        .reconstructedStep]
  | .supplyMagneticCoefficient =>
      [originalPaper 345
        "identify the selected parity-sensitive kinetic coefficients"
        .reconstructedStep]
  | .deriveGeneralReciprocity =>
      [originalPaper 345
        "compose regression, correlation, and coefficient readout into equations (18a)-(18c) and (18 prime)"
        .reconstructedStep]
  | .deriveEqualParityReciprocity =>
      [originalPaper 345 "specialize equation (18) to equal parity"
        .reconstructedStep]
  | .deriveOppositeParityAntisymmetry =>
      [originalPaper 345 "specialize equation (18c) to opposite parity"
        .reconstructedStep]
  | .stateThermomolecularSetup =>
      [originalPaper 345 "set up linear molecular and energy transport"]
  | .supplyThermomolecularCalculation =>
      [originalPaper 345 "calculate the reciprocal pressure relation"
        .reconstructedStep]
  | .statePseudoThermostaticAssessment =>
      [originalPaper 346 "assess the virtual entropy derivation"]
  | .deriveThermomolecularResult =>
      [originalPaper 346 "retain success without thermodynamic justification"
        .reconstructedStep]
  | .stateHeatCurrentSetup =>
      [originalPaper 346 "identify current divergence as the observable quantity"]
  | .stateDivergenceBridge =>
      [originalPaper 347 "equate physical effects under admissible divergence-free shifts"]
  | .supplyHeatAmbiguityCalculation =>
      [originalPaper 347 "calculate the antisymmetric divergence-free freedom"
        .reconstructedStep]
  | .stateHeatConvention =>
      [originalPaper 348 "impose vacuum and sample-shape convention"]
  | .supplyHeatConventionCalculation =>
      [originalPaper 348 "select the symmetric representative"
        .reconstructedStep]
  | .deriveHeatCurrentResult =>
      [originalPaper 348 "separate physical ambiguity from conventional symmetry"
        .reconstructedStep]
  | .stateElectricalSetup =>
      [originalPaper 348 "attach capacitors to the four-pole"]
  | .supplySelectedFourPoleCalculation =>
      [originalPaper 349 "derive reciprocity for one arbitrary four-pole"
        .reconstructedStep]
  | .stateAllFourPoles =>
      [originalPaper 349 "quantify over all lead arrangements"]
  | .stateOneFourPoleInsufficient =>
      [originalPaper 350 "reject inference from one special four-pole"]
  | .supplyTensorCalculation =>
      [originalPaper 349 "sum the rectangular-plate family"
        .reconstructedStep]
  | .stateZeroFieldInvariant =>
      [originalPaper 349 "use ordinary reversal at zero field"]
  | .stateMagneticRelation =>
      [originalPaper 350 "state R_ik(H) equals R_ki(-H)"]
  | .supplyMagneticCalculation =>
      [originalPaper 350 "split resistance into even symmetric and odd Hall parts"
        .reconstructedStep]
  | .deriveElectricalResult =>
      [originalPaper 350 "combine all-four-pole and magnetic conclusions"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def statisticsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fluctuationStatistics,
    kind := .equilibriumFluctuationStatistics,
    dependsOn := [],
    steps := [.stateStatisticsSetup, .supplyStatisticsCalculation,
      .deriveStatisticsResult],
    outputs := [.statisticsResult] }

def correlationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correlationParity,
    kind := .paritySensitiveMicroscopicReversal,
    dependsOn := [.fluctuationStatistics],
    steps := [.supplyParityCalculation, .stateCorrelationConditions,
      .stateCorrelationSetup, .supplyCorrelationCalculation,
      .deriveCorrelationResult],
    outputs := [.correlationResult] }

def regressionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regressionScope,
    kind := .independentRegressionHypothesis,
    dependsOn := [],
    steps := [.stateRegressionSetup, .stateRegressionHypothesis,
      .stateRegressionAssessment, .deriveRegressionResult],
    outputs := [.regressionResult] }

def reciprocalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reciprocalTransport,
    kind := .fieldReversedReciprocity,
    dependsOn := [.correlationParity, .regressionScope],
    steps := [.stateZeroSetup, .stateMagneticSetup,
      .supplyZeroCoefficient, .supplyMagneticCoefficient,
      .deriveGeneralReciprocity, .deriveEqualParityReciprocity,
      .deriveOppositeParityAntisymmetry],
    outputs := [.generalReciprocity, .equalParityReciprocity,
      .oppositeParityAntisymmetry] }

def thermomolecularRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermomolecularPressure,
    kind := .pseudoThermostaticQualification,
    dependsOn := [],
    steps := [.stateThermomolecularSetup,
      .supplyThermomolecularCalculation,
      .statePseudoThermostaticAssessment,
      .deriveThermomolecularResult],
    outputs := [.thermomolecularResult] }

def heatCurrentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heatCurrentRepresentation,
    kind := .currentRepresentativeAmbiguity,
    dependsOn := [],
    steps := [.stateHeatCurrentSetup, .stateDivergenceBridge,
      .supplyHeatAmbiguityCalculation, .stateHeatConvention,
      .supplyHeatConventionCalculation, .deriveHeatCurrentResult],
    outputs := [.heatCurrentResult] }

def electricalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .electricalFourPoles,
    kind := .fourPoleAndHallConsequences,
    dependsOn := [],
    steps := [.stateElectricalSetup,
      .supplySelectedFourPoleCalculation, .stateAllFourPoles,
      .stateOneFourPoleInsufficient, .supplyTensorCalculation,
      .stateZeroFieldInvariant, .stateMagneticRelation,
      .supplyMagneticCalculation, .deriveElectricalResult],
    outputs := [.electricalResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [statisticsRoute, correlationRoute, regressionRoute, reciprocalRoute,
    thermomolecularRoute, heatCurrentRoute, electricalRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Casimir's 1945 microscopic-reversibility analysis"
    sources := [originalPaper 343 "complete original article, pp. 343-350"]
    claims := claims
    steps := steps
    mainConclusion := .generalReciprocity }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem reciprocal_route_exposes_equations_eighteen_a_b_c_and_prime :
    reciprocalRoute.steps.contains .deriveGeneralReciprocity = true /\
      reciprocalRoute.steps.contains .deriveEqualParityReciprocity = true /\
        reciprocalRoute.steps.contains .deriveOppositeParityAntisymmetry =
          true /\
          reciprocalRoute.outputs.contains .generalReciprocity = true /\
            reciprocalRoute.outputs.contains .equalParityReciprocity = true /\
              reciprocalRoute.outputs.contains .oppositeParityAntisymmetry =
                true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    statisticsRoute.dependsOn = [] ∧
      correlationRoute.dependsOn = [.fluctuationStatistics] ∧
      regressionRoute.dependsOn = [] ∧
      reciprocalRoute.dependsOn =
        [.correlationParity, .regressionScope] ∧
      thermomolecularRoute.dependsOn = [] ∧
      heatCurrentRoute.dependsOn = [] ∧
      electricalRoute.dependsOn = [] := by
  native_decide

theorem fluctuation_correlation_and_regression_inputs_are_premise_free :
    argument.stepRule? .stateStatisticsSetup =
        some ([], .statisticsSetup) ∧
      argument.stepRule? .supplyStatisticsCalculation =
        some ([], .statisticsCalculation) ∧
      argument.stepRule? .supplyParityCalculation =
        some ([], .parityCalculation) ∧
      argument.stepRule? .stateCorrelationConditions =
        some ([], .correlationConditions) ∧
      argument.stepRule? .supplyCorrelationCalculation =
        some ([], .correlationCalculation) ∧
      argument.stepRule? .stateRegressionSetup =
        some ([], .regressionSetup) ∧
      argument.stepRule? .stateRegressionHypothesis =
        some ([], .regressionHypothesis) ∧
      argument.stepRule? .stateRegressionAssessment =
        some ([], .regressionAssessment) := by
  native_decide

theorem reciprocal_and_thermomolecular_inputs_are_premise_free :
    argument.stepRule? .stateZeroSetup =
        some ([], .zeroSetup) ∧
      argument.stepRule? .stateMagneticSetup =
        some ([], .magneticSetup) ∧
      argument.stepRule? .supplyZeroCoefficient =
        some ([], .zeroCoefficient) ∧
      argument.stepRule? .supplyMagneticCoefficient =
        some ([], .magneticCoefficient) ∧
      argument.stepRule? .stateThermomolecularSetup =
        some ([], .thermomolecularSetup) ∧
      argument.stepRule? .supplyThermomolecularCalculation =
        some ([], .thermomolecularCalculation) ∧
      argument.stepRule? .statePseudoThermostaticAssessment =
        some ([], .pseudoThermostaticAssessment) := by
  native_decide

theorem heat_current_inputs_are_premise_free :
    argument.stepRule? .stateHeatCurrentSetup =
        some ([], .heatCurrentSetup) ∧
      argument.stepRule? .stateDivergenceBridge =
        some ([], .divergenceBridge) ∧
      argument.stepRule? .supplyHeatAmbiguityCalculation =
        some ([], .heatAmbiguityCalculation) ∧
      argument.stepRule? .stateHeatConvention =
        some ([], .heatConvention) ∧
      argument.stepRule? .supplyHeatConventionCalculation =
        some ([], .heatConventionCalculation) := by
  native_decide

theorem electrical_inputs_are_premise_free :
    argument.stepRule? .stateElectricalSetup =
        some ([], .electricalSetup) ∧
      argument.stepRule? .supplySelectedFourPoleCalculation =
        some ([], .selectedFourPoleCalculation) ∧
      argument.stepRule? .stateAllFourPoles =
        some ([], .allFourPoles) ∧
      argument.stepRule? .stateOneFourPoleInsufficient =
        some ([], .oneFourPoleInsufficient) ∧
      argument.stepRule? .supplyTensorCalculation =
        some ([], .tensorCalculation) ∧
      argument.stepRule? .stateZeroFieldInvariant =
        some ([], .zeroFieldInvariant) ∧
      argument.stepRule? .stateMagneticRelation =
        some ([], .magneticRelation) ∧
      argument.stepRule? .supplyMagneticCalculation =
        some ([], .magneticCalculation) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveStatisticsResult =
        some ([.statisticsSetup, .statisticsCalculation],
          .statisticsResult) ∧
      argument.stepRule? .stateCorrelationSetup =
        some ([.statisticsResult, .parityCalculation,
          .correlationConditions], .correlationSetup) ∧
      argument.stepRule? .deriveCorrelationResult =
        some ([.correlationSetup, .correlationCalculation],
          .correlationResult) ∧
      argument.stepRule? .deriveRegressionResult =
        some ([.regressionSetup, .regressionHypothesis,
          .regressionAssessment], .regressionResult) ∧
      argument.stepRule? .deriveGeneralReciprocity =
        some ([.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient],
          .generalReciprocity) ∧
      argument.stepRule? .deriveEqualParityReciprocity =
        some ([.generalReciprocity, .correlationResult],
          .equalParityReciprocity) ∧
      argument.stepRule? .deriveOppositeParityAntisymmetry =
        some ([.generalReciprocity, .correlationResult],
          .oppositeParityAntisymmetry) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveThermomolecularResult =
        some ([.thermomolecularSetup, .thermomolecularCalculation,
          .pseudoThermostaticAssessment], .thermomolecularResult) ∧
      argument.stepRule? .deriveHeatCurrentResult =
        some ([.heatCurrentSetup, .divergenceBridge,
          .heatAmbiguityCalculation, .heatConvention,
          .heatConventionCalculation], .heatCurrentResult) ∧
      argument.stepRule? .deriveElectricalResult =
        some ([.electricalSetup, .selectedFourPoleCalculation,
          .allFourPoles, .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation],
          .electricalResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .correlationResult .deriveStatisticsResult ∧
      argument.ClaimReliesOnStep
        .correlationResult .stateCorrelationConditions ∧
      argument.ClaimReliesOnStep
        .generalReciprocity .deriveCorrelationResult ∧
      argument.ClaimReliesOnStep
        .generalReciprocity .deriveRegressionResult ∧
      argument.ClaimReliesOnStep
        .generalReciprocity .supplyZeroCoefficient ∧
      argument.ClaimReliesOnStep
        .generalReciprocity .supplyMagneticCoefficient := by
  native_decide

theorem reciprocal_transport_retains_regression_principle :
    argument.ClaimReliesOnJustification
      .generalReciprocity .physicalPrinciple := by decide

theorem heat_current_result_retains_interpretive_convention :
    argument.ClaimReliesOnJustification
      .heatCurrentResult .interpretiveInference := by decide

theorem electrical_tensor_result_retains_all_four_pole_calculation :
    argument.ClaimReliesOnJustification
      .electricalResult .paperDerivation := by decide

end PhysicsLogic.Papers.Casimir1945
