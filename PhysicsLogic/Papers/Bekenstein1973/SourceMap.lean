import PhysicsLogic.Logic.Route

/-!
# Bekenstein 1973 Source Map

Auxiliary provenance and paper order for
`PhysicsLogic.Papers.Bekenstein1973`.  The graph records no physical premise
or conclusion by itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bekenstein1973

open PhysicsLogic.Logic

inductive Atom where
  | mechanicalSetup
  | mechanicalCalculation
  | mechanicalInterpretation
  | mechanicalResult
  | informationSetup
  | informationInterpretation
  | informationResult
  | functionalFormSetup
  | mergerDimensionalCalculation
  | functionalFormInterpretation
  | equationFourteenFormula
  | functionalFormResult
  | oneBitSetup
  | particleCaptureCalculation
  | oneBitMatchingCalculation
  | equationsFifteenSixteenFormula
  | coefficientAssessment
  | coefficientResult
  | generalizedLawSetup
  | informationCompensationCalculation
  | generalizedLawInterpretation
  | equationNineteenFormula
  | generalizedLawResult
  | oscillatorSetup
  | oscillatorCalculation
  | oscillatorInterpretation
  | oscillatorResult
  | thermalBeamSetup
  | thermalBeamCalculation
  | thermalBeamInterpretation
  | thermalBeamResult
  | filteredBeamSetup
  | filteredBeamCalculation
  | filteredBeamAssessment
  | filteredBeamResult
  | singleQuantumSetup
  | singleQuantumCalculation
  | singleQuantumInterpretation
  | singleQuantumResult
  | gerochSetup
  | gerochCalculation
  | gerochInterpretation
  | gerochResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | mechanicalSetup
  | mechanicalCalculation
  | mechanicalInterpretation
  | mechanicalResult
  | informationSetup
  | informationInterpretation
  | informationResult
  | functionalFormSetup
  | mergerDimensionalCalculation
  | functionalFormInterpretation
  | equationFourteenFormula
  | functionalFormResult
  | oneBitSetup
  | particleCaptureCalculation
  | oneBitMatchingCalculation
  | equationsFifteenSixteenFormula
  | coefficientAssessment
  | coefficientResult
  | generalizedLawSetup
  | informationCompensationCalculation
  | generalizedLawInterpretation
  | equationNineteenFormula
  | generalizedLawResult
  | oscillatorSetup
  | oscillatorCalculation
  | oscillatorInterpretation
  | oscillatorResult
  | thermalBeamSetup
  | thermalBeamCalculation
  | thermalBeamInterpretation
  | thermalBeamResult
  | filteredBeamSetup
  | filteredBeamCalculation
  | filteredBeamAssessment
  | filteredBeamResult
  | singleQuantumSetup
  | singleQuantumCalculation
  | singleQuantumInterpretation
  | singleQuantumResult
  | gerochSetup
  | gerochCalculation
  | gerochInterpretation
  | gerochResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMechanicalSetup
  | supplyMechanicalCalculation
  | supplyMechanicalInterpretation
  | interpretMechanicalAnalogy
  | stateInformationSetup
  | supplyInformationInterpretation
  | deriveInformationResult
  | stateFunctionalFormSetup
  | supplyMergerDimensionalCalculation
  | supplyFunctionalFormInterpretation
  | retainEquationFourteenFormula
  | interpretFunctionalForm
  | stateOneBitSetup
  | supplyParticleCaptureCalculation
  | supplyOneBitMatching
  | retainEquationsFifteenSixteenFormula
  | supplyCoefficientAssessment
  | assessCoefficient
  | stateGeneralizedLawSetup
  | supplyInformationCompensation
  | supplyGeneralizedLawInterpretation
  | retainEquationNineteenFormula
  | interpretGeneralizedLaw
  | stateOscillatorSetup
  | supplyOscillatorCalculation
  | supplyOscillatorInterpretation
  | deriveOscillatorResult
  | stateThermalBeamSetup
  | supplyThermalBeamCalculation
  | supplyThermalBeamInterpretation
  | deriveThermalBeamResult
  | stateFilteredBeamSetup
  | supplyFilteredBeamCalculation
  | supplyFilteredBeamAssessment
  | assessFilteredBeam
  | stateSingleQuantumSetup
  | supplySingleQuantumCalculation
  | supplySingleQuantumInterpretation
  | deriveSingleQuantumResult
  | stateGerochSetup
  | supplyGerochCalculation
  | supplyGerochInterpretation
  | interpretGerochResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | mechanicalAnalogy
  | informationEntropy
  | areaEntropyFunctionalForm
  | oneBitCoefficient
  | generalizedSecondLaw
  | oscillatorTest
  | thermalBeamTest
  | filteredBeamFluctuationResolution
  | individualQuantumTest
  | gerochEngine
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | blackHoleMechanicsAnalogy
  | inaccessibleInformationInterpretation
  | mergerAndDimensionalSelection
  | semiclassicalOneBitMatching
  | generalizedEntropyCompensation
  | finiteThermalSystemTest
  | geometricalOpticsRadiationTest
  | statisticalRegimeDiagnosis
  | quantumByQuantumAccounting
  | finiteBoxHeatEngine
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. D. Bekenstein, Black Holes and Entropy, Physical Review D 7, 2333-2346 (1973)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ page) description relation

def equation
    (label page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("equation " ++ label ++ ", journal page " ++ page) description relation

def sectionRef
    (sectionName pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("section " ++ sectionName ++ ", journal pages " ++ pages)
      description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .mechanicalSetup .mechanicalSetup .setupPremise
      [sectionRef "II" "2333-2335"
        "select a stationary Kerr black hole, its horizon area, and the classical area and irreducible-mass results"],
    paperClaim .mechanicalCalculation .mechanicalCalculation .intermediate
      [equation "(1)-(9)" "2334-2335"
        "retain the value-level irreducible-mass, degraded-energy, thermodynamic-reference, Kerr-geometry, and Kerr first-law formulas while treating their derivation as an imported calculation"
        .reconstructedStep],
    paperClaim .mechanicalInterpretation .mechanicalInterpretation
      .intermediate
      [journalPage "2334-2335"
        "supply the formal thermodynamic-analogy interpretation contract"
        .reconstructedStep],
    paperClaim .mechanicalResult .mechanicalResult .mainConclusion
      [journalPage "2334-2335"
        "area increase, degraded energy, nonnegative surface coefficient, and work terms form a thermodynamic analogy while retaining the selected equations (1)-(9) readout"],

    paperClaim .informationSetup .informationSetup .setupPremise
      [sectionRef "III" "2335-2336"
        "describe entropy as missing information and a stationary black hole by exterior mass, charge, and angular momentum"],
    paperClaim .informationInterpretation .informationInterpretation .intermediate
      [journalPage "2336"
        "interpret the selected black-hole entropy quantitatively as inaccessible information about interior formation histories"],
    paperClaim .informationResult .informationResult .mainConclusion
      [equation "(12)" "2336"
        "the inaccessible-information interpretation, area monotonicity, and exterior nondecrease support the selected black-hole entropy"],

    paperClaim .functionalFormSetup .functionalFormSetup .setupPremise
      [journalPage "2336-2337"
        "compare square-root and linear functions of rationalized area under black-hole merger"],
    paperClaim .mergerDimensionalCalculation
      .mergerDimensionalCalculation .intermediate
      [equation "(12)-(14)" "2336-2337"
        "reject square-root scaling through the Schwarzschild merger mass contradiction and introduce the Planck area"
        .reconstructedStep],
    paperClaim .functionalFormInterpretation
      .functionalFormInterpretation .intermediate
      [equation "(14)" "2337"
        "supply the interpretation selecting the scoped linear Planck-area form"
        .reconstructedStep],
    paperClaim .equationFourteenFormula .equationFourteenFormula
      .intermediate
      [equation "(14)" "2337"
        "retain the value-level area-entropy relation with the selected dimensionless coefficient"],
    paperClaim .functionalFormResult .functionalFormResult .mainConclusion
      [equation "(14)" "2337"
        "adopt entropy proportional to area over Planck area with a positive dimensionless coefficient of order unity"],

    paperClaim .oneBitSetup .oneBitSetup .setupPremise
      [sectionRef "IV and Appendix A" "2337-2338, 2343-2345"
        "capture a finite-radius elementary particle by a Kerr black hole using the generalized Christodoulou process"],
    paperClaim .particleCaptureCalculation
      .particleCaptureCalculation .intermediate
      [equation "(15), (A15)" "2338, 2345"
        "calculate the minimum rationalized-area increase and impose Compton or gravitational size bounds"
        .reconstructedStep],
    paperClaim .oneBitMatchingCalculation
      .oneBitMatchingCalculation .intermediate
      [equation "(16)" "2338"
        "match the minimum area increment to loss of at least one bit"
        .reconstructedStep],
    paperClaim .equationsFifteenSixteenFormula
      .equationsFifteenSixteenFormula .intermediate
      [equation "(15)-(16)" "2338"
        "retain the value-level minimum area increment and qualified one-bit entropy formula"],
    paperClaim .coefficientAssessment .coefficientAssessment .intermediate
      [journalPage "2338-2339"
        "supply the semiclassical coefficient, additivity, and characteristic-temperature assessment"
        .reconstructedStep],
    paperClaim .coefficientResult .coefficientResult .mainConclusion
      [journalPage "2338-2339"
        "obtain the proposed coefficient semiclassically, retain factor-of-two uncertainty, add black-hole entropies, and derive only a characteristic temperature"],

    paperClaim .generalizedLawSetup .generalizedLawSetup .setupPremise
      [sectionRef "V" "2339"
        "let a body carrying common entropy cross a black-hole horizon while statistical fluctuations are negligible"],
    paperClaim .informationCompensationCalculation
      .informationCompensationCalculation .intermediate
      [equation "(19)" "2339"
        "compare lost exterior entropy with the increase of inaccessible black-hole information"
        .reconstructedStep],
    paperClaim .generalizedLawInterpretation
      .generalizedLawInterpretation .intermediate
      [equation "(19)" "2339"
        "supply the statistical generalized-law interpretation contract"
        .reconstructedStep],
    paperClaim .equationNineteenFormula .equationNineteenFormula
      .intermediate
      [equation "(19)" "2339"
        "retain the value-level combined entropy change and nonnegativity relation"],
    paperClaim .generalizedLawResult .generalizedLawResult .mainConclusion
      [equation "(19)" "2339"
        "the sum of exterior and black-hole entropy never decreases within the statistical regime"],

    paperClaim .oscillatorSetup .oscillatorSetup .setupPremise
      [sectionRef "VI.A" "2339-2340"
        "place a thermal nonrelativistic harmonic oscillator in a finite box and capture it"],
    paperClaim .oscillatorCalculation .oscillatorCalculation .intermediate
      [equation "(20)-(24)" "2340"
        "calculate the canonical entropy, mean energy, size bound, and generalized entropy change"
        .reconstructedStep],
    paperClaim .oscillatorInterpretation .oscillatorInterpretation
      .intermediate
      [journalPage "2340"
        "supply the oscillator generalized-law interpretation contract"
        .reconstructedStep],
    paperClaim .oscillatorResult .oscillatorResult .mainConclusion
      [journalPage "2340"
        "the generalized second law holds throughout the nonrelativistic oscillator regime"],

    paperClaim .thermalBeamSetup .thermalBeamSetup .setupPremise
      [sectionRef "VI.B" "2340-2341"
        "aim a thermalized beam at a Kerr black hole in the geometrical-optics regime"],
    paperClaim .thermalBeamCalculation .thermalBeamCalculation .intermediate
      [equation "(25)-(29), Appendix B" "2340-2341, 2345"
        "calculate beam entropy, capture angular-momentum bounds, and black-hole entropy increase"
        .reconstructedStep],
    paperClaim .thermalBeamInterpretation .thermalBeamInterpretation
      .intermediate
      [journalPage "2341"
        "supply the geometrical-optics beam interpretation contract"
        .reconstructedStep],
    paperClaim .thermalBeamResult .thermalBeamResult .mainConclusion
      [journalPage "2341"
        "continuous thermal-beam capture obeys the generalized law within geometrical optics"],

    paperClaim .filteredBeamSetup .filteredBeamSetup .setupPremise
      [journalPage "2341"
        "filter out low frequencies and lower the nominal temperature independently of the cutoff"],
    paperClaim .filteredBeamCalculation .filteredBeamCalculation .intermediate
      [equation "(30)-(31)" "2341"
        "derive the apparent continuous-beam violation and calculate sparse mean occupation"
        .reconstructedStep],
    paperClaim .filteredBeamAssessment .filteredBeamAssessment .intermediate
      [journalPage "2341-2342"
        "supply the fluctuation-dominance assessment contract"
        .reconstructedStep],
    paperClaim .filteredBeamResult .filteredBeamResult .mainConclusion
      [journalPage "2341-2342"
        "dominant energy-concentration fluctuations invalidate the continuous-beam description exactly where the apparent violation occurs"],

    paperClaim .singleQuantumSetup .singleQuantumSetup .setupPremise
      [journalPage "2342"
        "replace the invalid continuous stream by capture of one definite-frequency quantum at a time"],
    paperClaim .singleQuantumCalculation .singleQuantumCalculation .intermediate
      [equation "(32)" "2342"
        "assign one bit to two polarizations and apply the individual capture bound"
        .reconstructedStep],
    paperClaim .singleQuantumInterpretation
      .singleQuantumInterpretation .intermediate
      [equation "(32)" "2342"
        "supply the quantum-by-quantum entropy interpretation contract"
        .reconstructedStep],
    paperClaim .singleQuantumResult .singleQuantumResult .mainConclusion
      [equation "(32)" "2342"
        "the generalized entropy change is positive for each captured quantum in the stated regime"],

    paperClaim .gerochSetup .gerochSetup .setupPremise
      [sectionRef "VII" "2342"
        "quasistatically lower a box of black-body radiation toward the horizon and compare with the point-box unit-efficiency argument"],
    paperClaim .gerochCalculation .gerochCalculation .intermediate
      [equation "(33)-(37), Appendix C" "2342-2343, 2345"
        "calculate finite-radius horizon energy, efficiency, wavelength-size bound, and entropy changes"
        .reconstructedStep],
    paperClaim .gerochInterpretation .gerochInterpretation .intermediate
      [journalPage "2343"
        "supply the reversible-engine and generalized-entropy interpretation contract"
        .reconstructedStep],
    paperClaim .gerochResult .gerochResult .mainConclusion
      [journalPage "2343"
        "the process is no more efficient than the corresponding reversible heat engine and obeys both the Kelvin and generalized second laws"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete journal article"
        "assemble the mechanics, information, coefficient, generalized-law, example, fluctuation, quantum, and heat-engine routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMechanicalSetup, premises := [],
      conclusion := .mechanicalSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplyMechanicalCalculation, premises := [],
      conclusion := .mechanicalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyMechanicalInterpretation, premises := [],
      conclusion := .mechanicalInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .interpretMechanicalAnalogy,
      premises := [.mechanicalSetup, .mechanicalCalculation,
        .mechanicalInterpretation],
      conclusion := .mechanicalResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateInformationSetup, premises := [],
      conclusion := .informationSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyInformationInterpretation,
      premises := [],
      conclusion := .informationInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveInformationResult,
      premises := [.mechanicalResult, .informationSetup,
        .informationInterpretation],
      conclusion := .informationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFunctionalFormSetup, premises := [],
      conclusion := .functionalFormSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyMergerDimensionalCalculation,
      premises := [],
      conclusion := .mergerDimensionalCalculation,
      inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyFunctionalFormInterpretation, premises := [],
      conclusion := .functionalFormInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainEquationFourteenFormula,
      premises := [.informationResult, .functionalFormSetup,
        .mergerDimensionalCalculation, .functionalFormInterpretation],
      conclusion := .equationFourteenFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .interpretFunctionalForm,
      premises := [.informationResult, .functionalFormSetup,
        .mergerDimensionalCalculation, .functionalFormInterpretation],
      conclusion := .functionalFormResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateOneBitSetup, premises := [],
      conclusion := .oneBitSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyParticleCaptureCalculation,
      premises := [],
      conclusion := .particleCaptureCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyOneBitMatching,
      premises := [],
      conclusion := .oneBitMatchingCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyCoefficientAssessment, premises := [],
      conclusion := .coefficientAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainEquationsFifteenSixteenFormula,
      premises := [.functionalFormResult, .oneBitSetup,
        .particleCaptureCalculation, .oneBitMatchingCalculation,
        .coefficientAssessment],
      conclusion := .equationsFifteenSixteenFormula,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .assessCoefficient,
      premises := [.functionalFormResult, .oneBitSetup,
        .particleCaptureCalculation,
        .oneBitMatchingCalculation, .coefficientAssessment],
      conclusion := .coefficientResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateGeneralizedLawSetup, premises := [],
      conclusion := .generalizedLawSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyInformationCompensation,
      premises := [],
      conclusion := .informationCompensationCalculation,
      inference := .computation,
      justification := .interpretiveInference },
    { id := .supplyGeneralizedLawInterpretation, premises := [],
      conclusion := .generalizedLawInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainEquationNineteenFormula,
      premises := [.informationResult, .generalizedLawSetup,
        .informationCompensationCalculation, .generalizedLawInterpretation],
      conclusion := .equationNineteenFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .interpretGeneralizedLaw,
      premises := [.informationResult, .generalizedLawSetup,
        .informationCompensationCalculation, .generalizedLawInterpretation],
      conclusion := .generalizedLawResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOscillatorSetup, premises := [],
      conclusion := .oscillatorSetup, inference := .reduction,
      justification := .definition },
    { id := .supplyOscillatorCalculation,
      premises := [],
      conclusion := .oscillatorCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyOscillatorInterpretation, premises := [],
      conclusion := .oscillatorInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveOscillatorResult,
      premises := [.generalizedLawResult, .coefficientResult,
        .oscillatorSetup, .oscillatorCalculation,
        .oscillatorInterpretation],
      conclusion := .oscillatorResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateThermalBeamSetup, premises := [],
      conclusion := .thermalBeamSetup, inference := .reduction,
      justification := .controlledApproximation },
    { id := .supplyThermalBeamCalculation,
      premises := [],
      conclusion := .thermalBeamCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyThermalBeamInterpretation, premises := [],
      conclusion := .thermalBeamInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveThermalBeamResult,
      premises := [.generalizedLawResult, .coefficientResult,
        .thermalBeamSetup, .thermalBeamCalculation,
        .thermalBeamInterpretation],
      conclusion := .thermalBeamResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFilteredBeamSetup, premises := [],
      conclusion := .filteredBeamSetup, inference := .reduction,
      justification := .controlledApproximation },
    { id := .supplyFilteredBeamCalculation,
      premises := [],
      conclusion := .filteredBeamCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyFilteredBeamAssessment, premises := [],
      conclusion := .filteredBeamAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .assessFilteredBeam,
      premises := [.thermalBeamResult, .filteredBeamSetup,
        .filteredBeamCalculation, .filteredBeamAssessment],
      conclusion := .filteredBeamResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateSingleQuantumSetup, premises := [],
      conclusion := .singleQuantumSetup, inference := .reduction,
      justification := .physicalPrinciple },
    { id := .supplySingleQuantumCalculation,
      premises := [],
      conclusion := .singleQuantumCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplySingleQuantumInterpretation, premises := [],
      conclusion := .singleQuantumInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSingleQuantumResult,
      premises := [.filteredBeamResult, .thermalBeamResult,
        .singleQuantumSetup, .singleQuantumCalculation,
        .singleQuantumInterpretation],
      conclusion := .singleQuantumResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGerochSetup, premises := [],
      conclusion := .gerochSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyGerochCalculation,
      premises := [],
      conclusion := .gerochCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyGerochInterpretation, premises := [],
      conclusion := .gerochInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .interpretGerochResult,
      premises := [.generalizedLawResult, .coefficientResult,
        .gerochSetup, .gerochCalculation, .gerochInterpretation],
      conclusion := .gerochResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleCompleteResult,
      premises := [.mechanicalResult, .informationResult,
        .functionalFormResult, .coefficientResult, .generalizedLawResult,
        .oscillatorResult, .thermalBeamResult, .filteredBeamResult,
        .singleQuantumResult, .gerochResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateMechanicalSetup =>
      [sectionRef "I-II" "2333-2335" "state the classical mechanics inputs"]
  | .supplyMechanicalCalculation =>
      [equation "(1)-(9)" "2334-2335" "calculate the mechanics analogy"
        .reconstructedStep]
  | .supplyMechanicalInterpretation =>
      [journalPage "2334-2335"
        "supply the formal thermodynamic-analogy interpretation"]
  | .interpretMechanicalAnalogy =>
      [journalPage "2334-2335" "interpret the formal thermodynamic parallel"]
  | .stateInformationSetup =>
      [sectionRef "III" "2335-2336" "state the information-theory setup"]
  | .supplyInformationInterpretation =>
      [journalPage "2336"
        "identify black-hole entropy with inaccessible interior information"]
  | .deriveInformationResult =>
      [equation "(12)" "2336" "retain area-monotone black-hole entropy"]
  | .stateFunctionalFormSetup =>
      [journalPage "2336-2337" "state the competing area functions"]
  | .supplyMergerDimensionalCalculation =>
      [equation "(12)-(14)" "2336-2337" "perform merger and dimensional tests"
        .reconstructedStep]
  | .supplyFunctionalFormInterpretation =>
      [equation "(14)" "2337" "supply the scoped linear-form interpretation"]
  | .retainEquationFourteenFormula =>
      [equation "(14)" "2337" "retain the printed area-entropy formula"]
  | .interpretFunctionalForm =>
      [equation "(14)" "2337" "select linear Planck-area scaling"]
  | .stateOneBitSetup =>
      [sectionRef "IV" "2337-2338" "state finite-particle capture"]
  | .supplyParticleCaptureCalculation =>
      [equation "(15), (A15)" "2338, 2345" "calculate minimum area increase"
        .reconstructedStep]
  | .supplyOneBitMatching =>
      [equation "(16)" "2338" "match one bit to the area increment"
        .reconstructedStep]
  | .retainEquationsFifteenSixteenFormula =>
      [equation "(15)-(16)" "2338"
        "retain the printed area increment and semiclassical entropy formula"]
  | .supplyCoefficientAssessment =>
      [journalPage "2338-2339"
        "supply the qualified coefficient and temperature assessment"]
  | .assessCoefficient =>
      [journalPage "2338-2339" "retain the coefficient uncertainty"]
  | .stateGeneralizedLawSetup =>
      [sectionRef "V" "2339" "state body capture and statistical scope"]
  | .supplyInformationCompensation =>
      [equation "(19)" "2339" "calculate information compensation"
        .reconstructedStep]
  | .supplyGeneralizedLawInterpretation =>
      [equation "(19)" "2339" "supply the statistical-law interpretation"]
  | .retainEquationNineteenFormula =>
      [equation "(19)" "2339"
        "retain the printed combined entropy-change inequality"]
  | .interpretGeneralizedLaw =>
      [equation "(19)" "2339" "state generalized entropy nondecrease"]
  | .stateOscillatorSetup =>
      [sectionRef "VI.A" "2339-2340" "state the oscillator test"]
  | .supplyOscillatorCalculation =>
      [equation "(20)-(24)" "2340" "calculate the oscillator inequality"
        .reconstructedStep]
  | .supplyOscillatorInterpretation =>
      [journalPage "2340" "supply the oscillator-law interpretation"]
  | .deriveOscillatorResult =>
      [journalPage "2340" "retain the nonrelativistic result"]
  | .stateThermalBeamSetup =>
      [sectionRef "VI.B" "2340-2341" "state geometrical-optics beam capture"]
  | .supplyThermalBeamCalculation =>
      [equation "(25)-(29)" "2340-2341" "calculate the beam inequality"
        .reconstructedStep]
  | .supplyThermalBeamInterpretation =>
      [journalPage "2341" "supply the geometrical-optics interpretation"]
  | .deriveThermalBeamResult =>
      [journalPage "2341" "retain the continuous-beam result"]
  | .stateFilteredBeamSetup =>
      [journalPage "2341" "state the filtered low-temperature beam"]
  | .supplyFilteredBeamCalculation =>
      [equation "(30)-(31)" "2341" "calculate sparse occupation"
        .reconstructedStep]
  | .supplyFilteredBeamAssessment =>
      [journalPage "2341-2342" "supply the fluctuation assessment"]
  | .assessFilteredBeam =>
      [journalPage "2341-2342" "diagnose breakdown of the continuous regime"]
  | .stateSingleQuantumSetup =>
      [journalPage "2342" "switch to quantum-by-quantum accounting"]
  | .supplySingleQuantumCalculation =>
      [equation "(32)" "2342" "calculate the individual entropy balance"
        .reconstructedStep]
  | .supplySingleQuantumInterpretation =>
      [equation "(32)" "2342" "supply the individual-quantum interpretation"]
  | .deriveSingleQuantumResult =>
      [equation "(32)" "2342" "retain positive generalized entropy change"]
  | .stateGerochSetup =>
      [sectionRef "VII" "2342" "state the box-lowering thought experiment"]
  | .supplyGerochCalculation =>
      [equation "(33)-(37)" "2342-2343" "calculate finite-box efficiency"
        .reconstructedStep]
  | .supplyGerochInterpretation =>
      [journalPage "2343" "supply the reversible-engine interpretation"]
  | .interpretGerochResult =>
      [journalPage "2343" "compare with the reversible heat engine"]
  | .assembleCompleteResult =>
      [originalPaper "complete journal article"
        "assemble all ten scoped routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def mechanicalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .mechanicalAnalogy, kind := .blackHoleMechanicsAnalogy,
    dependsOn := [],
    steps := [.stateMechanicalSetup, .supplyMechanicalCalculation,
      .supplyMechanicalInterpretation, .interpretMechanicalAnalogy],
    outputs := [.mechanicalResult] }

def informationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .informationEntropy, kind := .inaccessibleInformationInterpretation,
    dependsOn := [.mechanicalAnalogy],
    steps := [.stateInformationSetup, .supplyInformationInterpretation,
      .deriveInformationResult],
    outputs := [.informationResult] }

def functionalFormRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .areaEntropyFunctionalForm, kind := .mergerAndDimensionalSelection,
    dependsOn := [.informationEntropy],
    steps := [.stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
      .supplyFunctionalFormInterpretation, .retainEquationFourteenFormula,
      .interpretFunctionalForm],
    outputs := [.equationFourteenFormula, .functionalFormResult] }

def coefficientRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneBitCoefficient, kind := .semiclassicalOneBitMatching,
    dependsOn := [.areaEntropyFunctionalForm],
    steps := [.stateOneBitSetup, .supplyParticleCaptureCalculation,
      .supplyOneBitMatching, .supplyCoefficientAssessment,
      .retainEquationsFifteenSixteenFormula, .assessCoefficient],
    outputs := [.equationsFifteenSixteenFormula, .coefficientResult] }

def generalizedLawRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalizedSecondLaw, kind := .generalizedEntropyCompensation,
    dependsOn := [.informationEntropy],
    steps := [.stateGeneralizedLawSetup, .supplyInformationCompensation,
      .supplyGeneralizedLawInterpretation, .retainEquationNineteenFormula,
      .interpretGeneralizedLaw],
    outputs := [.equationNineteenFormula, .generalizedLawResult] }

def oscillatorRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oscillatorTest, kind := .finiteThermalSystemTest,
    dependsOn := [.generalizedSecondLaw, .oneBitCoefficient],
    steps := [.stateOscillatorSetup, .supplyOscillatorCalculation,
      .supplyOscillatorInterpretation, .deriveOscillatorResult],
    outputs := [.oscillatorResult] }

def thermalBeamRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermalBeamTest, kind := .geometricalOpticsRadiationTest,
    dependsOn := [.generalizedSecondLaw, .oneBitCoefficient],
    steps := [.stateThermalBeamSetup, .supplyThermalBeamCalculation,
      .supplyThermalBeamInterpretation, .deriveThermalBeamResult],
    outputs := [.thermalBeamResult] }

def filteredBeamRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .filteredBeamFluctuationResolution,
    kind := .statisticalRegimeDiagnosis,
    dependsOn := [.thermalBeamTest],
    steps := [.stateFilteredBeamSetup, .supplyFilteredBeamCalculation,
      .supplyFilteredBeamAssessment, .assessFilteredBeam],
    outputs := [.filteredBeamResult] }

def singleQuantumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .individualQuantumTest, kind := .quantumByQuantumAccounting,
    dependsOn := [.filteredBeamFluctuationResolution],
    steps := [.stateSingleQuantumSetup, .supplySingleQuantumCalculation,
      .supplySingleQuantumInterpretation, .deriveSingleQuantumResult],
    outputs := [.singleQuantumResult] }

def gerochRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gerochEngine, kind := .finiteBoxHeatEngine,
    dependsOn := [.generalizedSecondLaw, .oneBitCoefficient],
    steps := [.stateGerochSetup, .supplyGerochCalculation,
      .supplyGerochInterpretation, .interpretGerochResult],
    outputs := [.gerochResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.mechanicalAnalogy, .informationEntropy,
      .areaEntropyFunctionalForm, .oneBitCoefficient,
      .generalizedSecondLaw, .oscillatorTest, .thermalBeamTest,
      .filteredBeamFluctuationResolution, .individualQuantumTest,
      .gerochEngine],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [mechanicalRoute, informationRoute, functionalFormRoute, coefficientRoute,
    generalizedLawRoute, oscillatorRoute, thermalBeamRoute,
    filteredBeamRoute, singleQuantumRoute, gerochRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Bekenstein black holes and entropy"
    sources :=
      [originalPaper "complete journal PDF"
        "original 14-page APS article with journal pagination"]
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
    mechanicalRoute.dependsOn = [] ∧
      informationRoute.dependsOn = [.mechanicalAnalogy] ∧
      functionalFormRoute.dependsOn = [.informationEntropy] ∧
      coefficientRoute.dependsOn = [.areaEntropyFunctionalForm] ∧
      generalizedLawRoute.dependsOn = [.informationEntropy] ∧
      oscillatorRoute.dependsOn =
        [.generalizedSecondLaw, .oneBitCoefficient] ∧
      thermalBeamRoute.dependsOn =
        [.generalizedSecondLaw, .oneBitCoefficient] ∧
      filteredBeamRoute.dependsOn = [.thermalBeamTest] ∧
      singleQuantumRoute.dependsOn =
        [.filteredBeamFluctuationResolution] ∧
      gerochRoute.dependsOn =
        [.generalizedSecondLaw, .oneBitCoefficient] ∧
      completeRoute.dependsOn =
        [.mechanicalAnalogy, .informationEntropy,
          .areaEntropyFunctionalForm, .oneBitCoefficient,
          .generalizedSecondLaw, .oscillatorTest, .thermalBeamTest,
          .filteredBeamFluctuationResolution, .individualQuantumTest,
          .gerochEngine] := by
  native_decide

theorem
    formula_routes_expose_equations_fourteen_through_sixteen_and_nineteen :
    argument.stepRule? .retainEquationFourteenFormula =
        some
          ([.informationResult, .functionalFormSetup,
            .mergerDimensionalCalculation, .functionalFormInterpretation],
            .equationFourteenFormula) ∧
      argument.stepRule? .retainEquationsFifteenSixteenFormula =
        some
          ([.functionalFormResult, .oneBitSetup,
            .particleCaptureCalculation, .oneBitMatchingCalculation,
            .coefficientAssessment],
            .equationsFifteenSixteenFormula) ∧
      argument.stepRule? .retainEquationNineteenFormula =
        some
          ([.informationResult, .generalizedLawSetup,
            .informationCompensationCalculation,
            .generalizedLawInterpretation],
            .equationNineteenFormula) ∧
      functionalFormRoute.outputs =
        [.equationFourteenFormula, .functionalFormResult] ∧
      coefficientRoute.outputs =
        [.equationsFifteenSixteenFormula, .coefficientResult] ∧
      generalizedLawRoute.outputs =
        [.equationNineteenFormula, .generalizedLawResult] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateMechanicalSetup =
        some ([], .mechanicalSetup) ∧
      argument.stepRule? .stateInformationSetup =
        some ([], .informationSetup) ∧
      argument.stepRule? .stateFunctionalFormSetup =
        some ([], .functionalFormSetup) ∧
      argument.stepRule? .stateOneBitSetup =
        some ([], .oneBitSetup) ∧
      argument.stepRule? .stateGeneralizedLawSetup =
        some ([], .generalizedLawSetup) ∧
      argument.stepRule? .stateOscillatorSetup =
        some ([], .oscillatorSetup) ∧
      argument.stepRule? .stateThermalBeamSetup =
        some ([], .thermalBeamSetup) ∧
      argument.stepRule? .stateFilteredBeamSetup =
        some ([], .filteredBeamSetup) ∧
      argument.stepRule? .stateSingleQuantumSetup =
        some ([], .singleQuantumSetup) ∧
      argument.stepRule? .stateGerochSetup =
        some ([], .gerochSetup) := by
  native_decide

def entropy_chain_contracts_are_independent : Prop :=
  argument.stepRule? .supplyMechanicalCalculation =
      some ([], .mechanicalCalculation) ∧
    argument.stepRule? .supplyMechanicalInterpretation =
      some ([], .mechanicalInterpretation) ∧
    argument.stepRule? .supplyInformationInterpretation =
      some ([], .informationInterpretation) ∧
    argument.stepRule? .supplyMergerDimensionalCalculation =
      some ([], .mergerDimensionalCalculation) ∧
    argument.stepRule? .supplyFunctionalFormInterpretation =
      some ([], .functionalFormInterpretation) ∧
    argument.stepRule? .supplyParticleCaptureCalculation =
      some ([], .particleCaptureCalculation) ∧
    argument.stepRule? .supplyOneBitMatching =
      some ([], .oneBitMatchingCalculation) ∧
    argument.stepRule? .supplyCoefficientAssessment =
      some ([], .coefficientAssessment) ∧
    argument.stepRule? .supplyInformationCompensation =
      some ([], .informationCompensationCalculation) ∧
    argument.stepRule? .supplyGeneralizedLawInterpretation =
      some ([], .generalizedLawInterpretation)

def quantitative_test_contracts_are_independent : Prop :=
  argument.stepRule? .supplyOscillatorCalculation =
      some ([], .oscillatorCalculation) ∧
    argument.stepRule? .supplyOscillatorInterpretation =
      some ([], .oscillatorInterpretation) ∧
    argument.stepRule? .supplyThermalBeamCalculation =
      some ([], .thermalBeamCalculation) ∧
    argument.stepRule? .supplyThermalBeamInterpretation =
      some ([], .thermalBeamInterpretation) ∧
    argument.stepRule? .supplyGerochCalculation =
      some ([], .gerochCalculation) ∧
    argument.stepRule? .supplyGerochInterpretation =
      some ([], .gerochInterpretation)

def beam_descendant_contracts_are_independent : Prop :=
  argument.stepRule? .supplyFilteredBeamCalculation =
      some ([], .filteredBeamCalculation) ∧
    argument.stepRule? .supplyFilteredBeamAssessment =
      some ([], .filteredBeamAssessment) ∧
    argument.stepRule? .supplySingleQuantumCalculation =
      some ([], .singleQuantumCalculation) ∧
    argument.stepRule? .supplySingleQuantumInterpretation =
      some ([], .singleQuantumInterpretation)

private theorem entropy_chain_contracts_are_independent_hold :
    entropy_chain_contracts_are_independent := by
  unfold entropy_chain_contracts_are_independent
  native_decide

private theorem quantitative_test_contracts_are_independent_hold :
    quantitative_test_contracts_are_independent := by
  unfold quantitative_test_contracts_are_independent
  native_decide

private theorem beam_descendant_contracts_are_independent_hold :
    beam_descendant_contracts_are_independent := by
  unfold beam_descendant_contracts_are_independent
  native_decide

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    entropy_chain_contracts_are_independent ∧
      quantitative_test_contracts_are_independent ∧
      beam_descendant_contracts_are_independent :=
  ⟨entropy_chain_contracts_are_independent_hold,
    quantitative_test_contracts_are_independent_hold,
    beam_descendant_contracts_are_independent_hold⟩

def entropy_chain_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .interpretMechanicalAnalogy =
        some ([.mechanicalSetup, .mechanicalCalculation,
          .mechanicalInterpretation], .mechanicalResult) ∧
    argument.stepRule? .deriveInformationResult =
        some ([.mechanicalResult, .informationSetup,
          .informationInterpretation], .informationResult) ∧
    argument.stepRule? .interpretFunctionalForm =
        some ([.informationResult, .functionalFormSetup,
          .mergerDimensionalCalculation, .functionalFormInterpretation],
          .functionalFormResult) ∧
    argument.stepRule? .assessCoefficient =
        some ([.functionalFormResult, .oneBitSetup,
          .particleCaptureCalculation, .oneBitMatchingCalculation,
          .coefficientAssessment],
          .coefficientResult) ∧
    argument.stepRule? .interpretGeneralizedLaw =
        some ([.informationResult, .generalizedLawSetup,
          .informationCompensationCalculation, .generalizedLawInterpretation],
          .generalizedLawResult)

def quantitative_test_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveOscillatorResult =
        some ([.generalizedLawResult, .coefficientResult,
          .oscillatorSetup, .oscillatorCalculation,
          .oscillatorInterpretation],
          .oscillatorResult) ∧
    argument.stepRule? .deriveThermalBeamResult =
        some ([.generalizedLawResult, .coefficientResult,
          .thermalBeamSetup, .thermalBeamCalculation,
          .thermalBeamInterpretation],
          .thermalBeamResult) ∧
    argument.stepRule? .interpretGerochResult =
        some ([.generalizedLawResult, .coefficientResult,
          .gerochSetup, .gerochCalculation, .gerochInterpretation],
          .gerochResult)

def beam_descendant_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .assessFilteredBeam =
        some ([.thermalBeamResult, .filteredBeamSetup,
          .filteredBeamCalculation, .filteredBeamAssessment],
          .filteredBeamResult) ∧
    argument.stepRule? .deriveSingleQuantumResult =
        some ([.filteredBeamResult, .thermalBeamResult,
          .singleQuantumSetup, .singleQuantumCalculation,
          .singleQuantumInterpretation],
          .singleQuantumResult)

private theorem entropy_chain_steps_name_inherited_outputs_hold :
    entropy_chain_steps_name_inherited_outputs := by
  unfold entropy_chain_steps_name_inherited_outputs
  native_decide

private theorem quantitative_test_steps_name_inherited_outputs_hold :
    quantitative_test_steps_name_inherited_outputs := by
  unfold quantitative_test_steps_name_inherited_outputs
  native_decide

private theorem beam_descendant_steps_name_inherited_outputs_hold :
    beam_descendant_steps_name_inherited_outputs := by
  unfold beam_descendant_steps_name_inherited_outputs
  native_decide

theorem dependent_steps_name_inherited_outputs :
    entropy_chain_steps_name_inherited_outputs ∧
      quantitative_test_steps_name_inherited_outputs ∧
      beam_descendant_steps_name_inherited_outputs := by
  exact
    ⟨entropy_chain_steps_name_inherited_outputs_hold,
      quantitative_test_steps_name_inherited_outputs_hold,
      beam_descendant_steps_name_inherited_outputs_hold⟩

theorem result_steps_apply_selected_inputs_and_contracts :
    entropy_chain_steps_name_inherited_outputs ∧
      quantitative_test_steps_name_inherited_outputs ∧
      beam_descendant_steps_name_inherited_outputs :=
  dependent_steps_name_inherited_outputs

def entropy_chain_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .informationResult .interpretMechanicalAnalogy ∧
    argument.ClaimReliesOnStep
        .functionalFormResult .deriveInformationResult ∧
    argument.ClaimReliesOnStep
        .coefficientResult .interpretFunctionalForm ∧
    argument.ClaimReliesOnStep
        .generalizedLawResult .deriveInformationResult

def quantitative_test_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .oscillatorResult .interpretGeneralizedLaw ∧
    argument.ClaimReliesOnStep
        .oscillatorResult .assessCoefficient ∧
    argument.ClaimReliesOnStep
        .thermalBeamResult .interpretGeneralizedLaw ∧
    argument.ClaimReliesOnStep
        .thermalBeamResult .assessCoefficient ∧
    argument.ClaimReliesOnStep
        .gerochResult .interpretGeneralizedLaw ∧
    argument.ClaimReliesOnStep
        .gerochResult .assessCoefficient

def beam_descendant_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .filteredBeamResult .deriveThermalBeamResult ∧
    argument.ClaimReliesOnStep
        .singleQuantumResult .assessFilteredBeam ∧
    argument.ClaimReliesOnStep
        .singleQuantumResult .deriveThermalBeamResult

private theorem entropy_chain_routes_consume_certified_outputs_hold :
    entropy_chain_routes_consume_certified_outputs := by
  unfold entropy_chain_routes_consume_certified_outputs
  native_decide

private theorem quantitative_test_routes_consume_certified_outputs_hold :
    quantitative_test_routes_consume_certified_outputs := by
  unfold quantitative_test_routes_consume_certified_outputs
  native_decide

private theorem beam_descendant_routes_consume_certified_outputs_hold :
    beam_descendant_routes_consume_certified_outputs := by
  unfold beam_descendant_routes_consume_certified_outputs
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    entropy_chain_routes_consume_certified_outputs ∧
      quantitative_test_routes_consume_certified_outputs ∧
      beam_descendant_routes_consume_certified_outputs := by
  exact
    ⟨entropy_chain_routes_consume_certified_outputs_hold,
      quantitative_test_routes_consume_certified_outputs_hold,
      beam_descendant_routes_consume_certified_outputs_hold⟩

theorem mechanical_result_retains_imported_calculated_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .mechanicalResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .mechanicalResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .mechanicalResult .interpretiveInference := by
  native_decide

theorem coefficient_result_retains_approximate_calculated_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .coefficientResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .coefficientResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .coefficientResult .interpretiveInference := by
  native_decide

theorem generalized_law_branches_before_quantitative_tests_rejoin_coefficient :
    argument.stepRule? .stateGeneralizedLawSetup =
        some ([], .generalizedLawSetup) ∧
      argument.stepRule? .supplyInformationCompensation =
        some ([], .informationCompensationCalculation) ∧
      argument.stepRule? .interpretGeneralizedLaw =
        some ([.informationResult, .generalizedLawSetup,
          .informationCompensationCalculation, .generalizedLawInterpretation],
          .generalizedLawResult) ∧
      generalizedLawRoute.dependsOn = [.informationEntropy] ∧
      argument.stepRule? .deriveOscillatorResult =
        some ([.generalizedLawResult, .coefficientResult,
          .oscillatorSetup, .oscillatorCalculation,
          .oscillatorInterpretation], .oscillatorResult) ∧
      oscillatorRoute.dependsOn =
        [.generalizedSecondLaw, .oneBitCoefficient] ∧
      argument.stepRule? .deriveThermalBeamResult =
        some ([.generalizedLawResult, .coefficientResult,
          .thermalBeamSetup, .thermalBeamCalculation,
          .thermalBeamInterpretation], .thermalBeamResult) ∧
      thermalBeamRoute.dependsOn =
        [.generalizedSecondLaw, .oneBitCoefficient] ∧
      argument.stepRule? .deriveSingleQuantumResult =
        some ([.filteredBeamResult, .thermalBeamResult,
          .singleQuantumSetup, .singleQuantumCalculation,
          .singleQuantumInterpretation], .singleQuantumResult) ∧
      argument.stepRule? .interpretGerochResult =
        some ([.generalizedLawResult, .coefficientResult,
          .gerochSetup, .gerochCalculation, .gerochInterpretation],
          .gerochResult) ∧
      gerochRoute.dependsOn =
        [.generalizedSecondLaw, .oneBitCoefficient] := by
  native_decide

theorem entropy_chain_depends_on_certified_predecessors :
    argument.ClaimReliesOnStep
        .informationResult .interpretMechanicalAnalogy ∧
      argument.ClaimReliesOnStep
        .functionalFormResult .deriveInformationResult ∧
      argument.ClaimReliesOnStep
        .coefficientResult .interpretFunctionalForm ∧
      argument.ClaimReliesOnStep
        .generalizedLawResult .deriveInformationResult := by
  native_decide

theorem quantitative_tests_depend_on_certified_entropy_and_coefficient_routes :
    argument.ClaimReliesOnStep
        .oscillatorResult .interpretGeneralizedLaw ∧
      argument.ClaimReliesOnStep
        .oscillatorResult .assessCoefficient ∧
      argument.ClaimReliesOnStep
        .thermalBeamResult .interpretGeneralizedLaw ∧
      argument.ClaimReliesOnStep
        .thermalBeamResult .assessCoefficient ∧
      argument.ClaimReliesOnStep
        .filteredBeamResult .deriveThermalBeamResult ∧
      argument.ClaimReliesOnStep
        .singleQuantumResult .assessFilteredBeam ∧
      argument.ClaimReliesOnStep
        .singleQuantumResult .deriveThermalBeamResult ∧
      argument.ClaimReliesOnStep
        .gerochResult .interpretGeneralizedLaw ∧
      argument.ClaimReliesOnStep
        .gerochResult .assessCoefficient := by
  native_decide

theorem filtered_beam_result_retains_approximate_calculated_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .filteredBeamResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .filteredBeamResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .filteredBeamResult .interpretiveInference := by
  native_decide

theorem geroch_result_retains_definition_and_calculation_status :
    argument.ClaimReliesOnJustification
        .gerochResult .definition ∧
      argument.ClaimReliesOnJustification
        .gerochResult .deferredCalculation := by
  native_decide

theorem complete_result_depends_on_every_scoped_branch :
    argument.ClaimReliesOnStep
        .completeResult .interpretMechanicalAnalogy ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveInformationResult ∧
      argument.ClaimReliesOnStep
        .completeResult .interpretFunctionalForm ∧
      argument.ClaimReliesOnStep
        .completeResult .assessCoefficient ∧
      argument.ClaimReliesOnStep
        .completeResult .interpretGeneralizedLaw ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveOscillatorResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveThermalBeamResult ∧
      argument.ClaimReliesOnStep
        .completeResult .assessFilteredBeam ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSingleQuantumResult ∧
      argument.ClaimReliesOnStep
        .completeResult .interpretGerochResult := by
  native_decide

end PhysicsLogic.Papers.Bekenstein1973
