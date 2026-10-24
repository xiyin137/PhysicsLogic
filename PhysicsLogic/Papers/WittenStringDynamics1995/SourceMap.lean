import PhysicsLogic.Logic.Route

/-!
# Witten 1995 String Dynamics Source Map

Source-local provenance for `String theory dynamics in various dimensions`.
The graph records the paper's dependency order; proposition-valued physical
semantics live in the paper root and coverage module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenStringDynamics1995

open PhysicsLogic.Logic

inductive Atom where
  | iibSetup | iibConjecture | iibCalculation | iibResult
  | rrChargeSetup | rrSeedAssumption | rrChargeCalculation
  | rrCompletionExpectation | rrChargeResult
  | rrTowerCalculation | rrTowerResult | rrTowerFormulaPackage
  | spectrumCalculation | spectrumInterpretation | spectrumResult
  | kaluzaKleinLocalSetup | kaluzaKleinCalculation
  | kaluzaKleinInterpretation | kaluzaKleinResult
  | radiusLocalSetup | radiusCalculation | radiusInterpretation | radiusResult
  | lowerUDualityLocalSetup | lowerDynamicsAssumption
  | lowerUDualityCalculation | lowerUDualityResult
  | infinityCalculation | infinityResult
  | sevenTypeIICalculation | sevenTypeIIResult
  | partiallySaturatedLocalSetup | partiallySaturatedCalculation
  | partiallySaturatedResult
  | generalTypeIICalculation | generalTypeIIResult
  | heteroticPuzzleSetup | heteroticPuzzleCalculation
  | heteroticPuzzleAssessment | heteroticPuzzleResult
  | sixDualitySetup | sixDualityConjecture
  | sixDualityCalculation | sixDualityResult
  | fiveScalingLocalSetup | fiveScalingCalculation | fiveScalingResult
  | fiveStateLocalSetup | fiveStateCalculation | fiveStateResult
  | fiveResolutionInterpretation | fiveResolutionResult
  | fourSDualityLocalSetup | fourSDualityCalculation | fourSDualityResult
  | gaugeLocalSetup | gaugeCalculation | gaugeLimitOrder
  | gaugeMechanismOpen | gaugeResult
  | sevenProposalSetup | sevenActionCalculation | sevenProposalResult
  | sevenLimitLocalSetup | scaledK3Assumption
  | sevenLimitCalculation | sevenLimitResult
  | typeISetup | typeIConjecture | typeICalculation
  | typeISpinorOpen | typeIE8Open | typeIResult
  | scopeAssessment | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | iibSetup | iibConjecture | iibCalculation | iibResult
  | rrChargeSetup | rrSeedAssumption | rrChargeCalculation
  | rrCompletionExpectation | rrChargeResult
  | rrTowerCalculation | rrTowerResult | rrTowerFormulaPackage
  | spectrumCalculation | spectrumInterpretation | spectrumResult
  | kaluzaKleinLocalSetup | kaluzaKleinCalculation
  | kaluzaKleinInterpretation | kaluzaKleinResult
  | radiusLocalSetup | radiusCalculation | radiusInterpretation | radiusResult
  | lowerUDualityLocalSetup | lowerDynamicsAssumption
  | lowerUDualityCalculation | lowerUDualityResult
  | infinityCalculation | infinityResult
  | sevenTypeIICalculation | sevenTypeIIResult
  | partiallySaturatedLocalSetup | partiallySaturatedCalculation
  | partiallySaturatedResult
  | generalTypeIICalculation | generalTypeIIResult
  | heteroticPuzzleSetup | heteroticPuzzleCalculation
  | heteroticPuzzleAssessment | heteroticPuzzleResult
  | sixDualitySetup | sixDualityConjecture
  | sixDualityCalculation | sixDualityResult
  | fiveScalingLocalSetup | fiveScalingCalculation | fiveScalingResult
  | fiveStateLocalSetup | fiveStateCalculation | fiveStateResult
  | fiveResolutionInterpretation | fiveResolutionResult
  | fourSDualityLocalSetup | fourSDualityCalculation | fourSDualityResult
  | gaugeLocalSetup | gaugeCalculation | gaugeLimitOrder
  | gaugeMechanismOpen | gaugeResult
  | sevenProposalSetup | sevenActionCalculation | sevenProposalResult
  | sevenLimitLocalSetup | scaledK3Assumption
  | sevenLimitCalculation | sevenLimitResult
  | typeISetup | typeIConjecture | typeICalculation
  | typeISpinorOpen | typeIE8Open | typeIResult
  | scopeAssessment | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateIIBSetup | assumeIIBConjecture | supplyIIBCalculation
  | deriveIIBResult
  | stateRRChargeSetup | assumeRRSeed | supplyRRChargeCalculation
  | retainRRCompletionExpectation | deriveRRChargeResult
  | supplyRRTowerCalculation | deriveRRTowerResult
  | retainRRTowerFormulaPackage
  | supplySpectrumCalculation | supplySpectrumInterpretation
  | deriveSpectrumResult
  | stateKaluzaKleinLocalSetup | supplyKaluzaKleinCalculation
  | supplyKaluzaKleinInterpretation | deriveKaluzaKleinResult
  | stateRadiusLocalSetup | supplyRadiusCalculation
  | supplyRadiusInterpretation | deriveRadiusResult
  | stateLowerUDualityLocalSetup | assumeLowerDynamics
  | supplyLowerUDualityCalculation | deriveLowerUDualityResult
  | supplyInfinityCalculation | deriveInfinityResult
  | supplySevenTypeIICalculation | deriveSevenTypeIIResult
  | statePartiallySaturatedLocalSetup | supplyPartiallySaturatedCalculation
  | derivePartiallySaturatedResult
  | supplyGeneralTypeIICalculation | deriveGeneralTypeIIResult
  | stateHeteroticPuzzleSetup | supplyHeteroticPuzzleCalculation
  | assessHeteroticPuzzle | deriveHeteroticPuzzleResult
  | stateSixDualitySetup | assumeSixDualityConjecture
  | supplySixDualityCalculation | deriveSixDualityResult
  | stateFiveScalingLocalSetup | supplyFiveScalingCalculation
  | deriveFiveScalingResult
  | stateFiveStateLocalSetup | supplyFiveStateCalculation
  | deriveFiveStateResult
  | supplyFiveResolutionInterpretation | deriveFiveResolutionResult
  | stateFourSDualityLocalSetup | supplyFourSDualityCalculation
  | deriveFourSDualityResult
  | stateGaugeLocalSetup | supplyGaugeCalculation
  | retainGaugeLimitOrder | retainGaugeMechanismOpen | deriveGaugeResult
  | stateSevenProposalSetup | supplySevenActionCalculation
  | deriveSevenProposalResult
  | stateSevenLimitLocalSetup | assumeScaledK3Applicability
  | supplySevenLimitCalculation | deriveSevenLimitResult
  | stateTypeISetup | assumeTypeIConjecture | supplyTypeICalculation
  | retainTypeISpinorOpen | retainTypeIE8Open | deriveTypeIResult
  | recordScopeAssessment | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | typeIIBDuality
  | ramondRamondChargeProvenance
  | ramondRamondTower
  | strongCouplingSpectrum
  | kaluzaKleinIdentification
  | strongCouplingRadius
  | lowerDimensionalUDuality
  | moduliInfinityReduction
  | sevenDimensionalTypeII
  | partiallySaturatedStates
  | lowerDimensionalTypeII
  | heteroticFivePuzzle
  | sixDimensionalStringDuality
  | heteroticFiveScaling
  | heteroticFiveStateMatching
  | heteroticFiveResolution
  | fourDimensionalSDuality
  | enhancedGaugeSymmetry
  | heteroticSevenProposal
  | heteroticSevenLimit
  | heteroticTypeIProposal
  | scope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | conjecturalTypeIIBDuality
  | ramondRamondChargeQuantization
  | protectedRamondRamondTower
  | sparseStrongCouplingSpectrum
  | nonperturbativeKaluzaKleinIdentification
  | paperLocalDecompactificationCalculation
  | lowerDimensionalUDualityMassFramework
  | maximallySplitBoundaryReduction
  | explicitSevenDimensionalClassification
  | partiallySaturatedStateTest
  | generalDynkinDegenerationClassification
  | unresolvedHeteroticInstantonSector
  | conjecturalStringStringDuality
  | fiveDimensionalScalingLimit
  | fiveDimensionalChargeSectorMatch
  | fiveDimensionalDualDescription
  | conditionalFourDimensionalSDuality
  | qualifiedEnhancedGaugeMatch
  | sevenDimensionalK3Proposal
  | orderedSevenDimensionalK3Limit
  | qualifiedHeteroticTypeIDuality
  | unresolvedScope
  | completePaperSynthesis
deriving DecidableEq, Repr

def originalPaper
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. Witten, String theory dynamics in various dimensions, arXiv:hep-th/9503124v2 (1995)"
    locator := "author TeX lines " ++ lines ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (lines description : String)
    (relation : SourceRelation := .directStatement) : Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [originalPaper lines description relation] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .iibSetup .iibSetup .setupPremise "220-244"
      "select Type IIB supergravity and its continuous SL(2,R) symmetry",
    paperClaim .iibConjecture .iibConjecture .setupPremise "230-244"
      "conjecture exact Type IIB SL(2,Z) strong-weak duality",
    paperClaim .iibCalculation .iibCalculation .intermediate "244-263"
      "combine conjectured SL(2,Z) with toroidal T-duality to generate U-duality"
      .reconstructedStep,
    paperClaim .iibResult .iibResult .mainConclusion "244-277"
      "conditionally control Type IIB and lower-dimensional Type II dualities",

    paperClaim .rrChargeSetup .rrChargeSetup .setupPremise "284-409"
      "select the Type IIA RR one-form, central charge, BPS bound, dilaton-independent kinetic term, and absence of elementary RR charge",
    paperClaim .rrSeedAssumption .rrSeedAssumption .setupPremise "390-423"
      "assume a nonzero RR-charged BPS state, supported by black-hole quantization and the large-torus U-duality argument",
    paperClaim .rrChargeCalculation .rrChargeCalculation .intermediate
      "423-459"
      "derive dilaton-independent charge quantum from charge conservation and the RR kinetic term"
      .reconstructedStep,
    paperClaim .rrCompletionExpectation .rrCompletionExpectation
      .intermediate "459-488"
      "expect one BPS multiplet for every allowed integer charge from quantization of arbitrary-charge extreme black holes",
    paperClaim .rrChargeResult .rrChargeResult .mainConclusion "409-488"
      "retain the seed assumption, charge-conservation argument, and explicit all-charge expectation",

    paperClaim .rrTowerCalculation .rrTowerCalculation .intermediate
      "320-528"
      "retain the RR/NS-NS dilaton prefactors, quantized central charge, BPS bound, saturated inverse-coupling tower, correction scales, and strong-coupling continuation"
      .reconstructedStep,
    paperClaim .rrTowerResult .rrTowerResult .mainConclusion "371-528"
      "obtain the assumption-dependent protected RR tower together with its selected BPS mass formula package",
    paperClaim .rrTowerFormulaPackage .rrTowerFormulaPackage .intermediate
      "320-528"
      "retain the selected RR/BPS mass formula package as an output of the established tower",

    paperClaim .spectrumCalculation .spectrumCalculation .intermediate
      "459-548"
      "derive weak-coupling decoupling, expected exp(-1/lambda) effects, spin-two content, and one minimum multiplet per charge"
      .reconstructedStep,
    paperClaim .spectrumInterpretation .spectrumInterpretation .intermediate
      "528-577"
      "reject a ten-dimensional local field theory and known string spectrum, and recognize the sparse Kaluza-Klein pattern"
      .reconstructedStep,
    paperClaim .spectrumResult .spectrumResult .mainConclusion "488-577"
      "retain the sparse light spin-two tower and its qualified Kaluza-Klein diagnosis",

    paperClaim .kaluzaKleinLocalSetup .kaluzaKleinLocalSetup .setupPremise
      "538-577" "select the eleven-dimensional circle compactification",
    paperClaim .kaluzaKleinCalculation .kaluzaKleinCalculation .intermediate
      "538-572" "match one Kaluza-Klein mode per integer to the RR charge and mass data"
      .reconstructedStep,
    paperClaim .kaluzaKleinInterpretation .kaluzaKleinInterpretation
      .intermediate "565-577"
      "identify the matched states and interpret the tower as evidence for an eleven-dimensional origin",
    paperClaim .kaluzaKleinResult .kaluzaKleinResult .evidence
      "565-577; 657-664"
      "support an eleven-dimensional compactified origin through both interpretation bridges",

    paperClaim .radiusLocalSetup .radiusLocalSetup .setupPremise "578-608"
      "reduce eleven-dimensional supergravity fields on a circle",
    paperClaim .radiusCalculation .radiusCalculation .intermediate "588-632"
      "perform the Weyl rescaling and retain e^(-2 phi)=e^(-3 gamma), r(lambda)=e^(2 phi/3)=lambda^(2/3), and the inverse-coupling Kaluza-Klein mass scale"
      .reconstructedStep,
    paperClaim .radiusInterpretation .radiusInterpretation .intermediate
      "634-667"
      "interpret radius growth, compactification-scale weak coupling, and restored eleven-dimensional Lorentz invariance",
    paperClaim .radiusResult .radiusResult .mainConclusion "634-671"
      "conditionally establish the Type IIA strong-coupling decompactification limit",

    paperClaim .lowerUDualityLocalSetup .lowerUDualityLocalSetup
      .setupPremise "672-751"
      "select the coset moduli space, charge lattice, and conjectured integral U-duality below ten dimensions",
    paperClaim .lowerDynamicsAssumption .lowerDynamicsAssumption
      .setupPremise "735-760"
      "assume that the smallest BPS mass scale is the smallest physical mass scale",
    paperClaim .lowerUDualityCalculation .lowerUDualityCalculation
      .intermediate "751-856"
      "construct the moduli-dependent central-charge map and invariant BPS mass formula"
      .reconstructedStep,
    paperClaim .lowerUDualityResult .lowerUDualityResult .mainConclusion
      "672-856"
      "establish the conditional lower-dimensional U-duality mass framework while retaining its dynamical assumption",

    paperClaim .infinityCalculation .infinityCalculation .intermediate
      "856-970"
      "reduce all moduli-space infinity directions to positive maximally split NS-NS coupling and radius directions"
      .reconstructedStep,
    paperClaim .infinityResult .infinityResult .mainConclusion "856-970"
      "establish the maximally split boundary reduction",

    paperClaim .sevenTypeIICalculation .sevenTypeIICalculation .intermediate
      "1062-1254"
      "calculate SL(5) charge weights, two maximal limits, two partial limits, and the emergent Lorentz mixing"
      .reconstructedStep,
    paperClaim .sevenTypeIIResult .sevenTypeIIResult .mainConclusion
      "1062-1254"
      "classify the explicit seven-dimensional weak-string, eleven-dimensional, and partial limits",

    paperClaim .partiallySaturatedLocalSetup .partiallySaturatedLocalSetup
      .setupPremise "1256-1303"
      "select the middle-sized partially saturated string states",
    paperClaim .partiallySaturatedCalculation .partiallySaturatedCalculation
      .intermediate "1256-1330"
      "distinguish null fully BPS charges from non-null partially saturated charges and compare their boundary masses"
      .reconstructedStep,
    paperClaim .partiallySaturatedResult .partiallySaturatedResult
      .mainConclusion "1303-1330"
      "retain string-scale half-BPS excitations at the string boundary, their decoupling at the eleven-dimensional boundary, and absent membrane evidence",

    paperClaim .generalTypeIICalculation .generalTypeIICalculation
      .intermediate "1331-1505"
      "classify rank 11-d boundary directions by Dynkin-node deletion and check the E7 four-dimensional cases"
      .reconstructedStep,
    paperClaim .generalTypeIIResult .generalTypeIIResult .mainConclusion
      "1331-1505"
      "conditionally classify exactly two maximal and the remaining partial Type II degenerations in dimensions four through nine",

    paperClaim .heteroticPuzzleSetup .heteroticPuzzleSetup .setupPremise
      "1506-1578"
      "dualize the five-dimensional two-form to a vector and select the instanton charge sector",
    paperClaim .heteroticPuzzleCalculation .heteroticPuzzleCalculation
      .intermediate "1520-1588"
      "derive the instanton electric current, half-supersymmetry, inverse-square-coupling mass, and large-circle support"
      .reconstructedStep,
    paperClaim .heteroticPuzzleAssessment .heteroticPuzzleAssessment
      .intermediate "1578-1622"
      "retain the uncontrolled collective-coordinate quantization and unestablished required BPS multiplet",
    paperClaim .heteroticPuzzleResult .heteroticPuzzleResult .mainConclusion
      "1578-1622" "establish the unresolved five-dimensional heterotic puzzle",

    paperClaim .sixDualitySetup .sixDualitySetup .setupPremise "1624-1648"
      "match six-dimensional supersymmetry, massless content, and moduli spaces",
    paperClaim .sixDualityConjecture .sixDualityConjecture .setupPremise
      "1628-1668" "conjecture exact heterotic/Type IIA string-string duality",
    paperClaim .sixDualityCalculation .sixDualityCalculation .intermediate
      "1697-1761"
      "match low-energy actions by Weyl rescaling and tensor dualization with opposite dilatons"
      .reconstructedStep,
    paperClaim .sixDualityResult .sixDualityResult .mainConclusion
      "1647-1761"
      "support but do not prove the exact weak-strong six-dimensional duality",

    paperClaim .fiveScalingLocalSetup .fiveScalingLocalSetup .setupPremise
      "1762-1787" "compactify the conjectured six-dimensional dual pair on a circle",
    paperClaim .fiveScalingCalculation .fiveScalingCalculation .intermediate
      "1787-1828"
      "calculate dual coupling and radius, T-dualize IIA to IIB, and retain control only at the compactification scale"
      .reconstructedStep,
    paperClaim .fiveScalingResult .fiveScalingResult .mainConclusion
      "1787-1828" "establish the large-circle Type IIB scaling limit",

    paperClaim .fiveStateLocalSetup .fiveStateLocalSetup .setupPremise
      "1829-1910"
      "select the three heterotic and Type II circle-reduced gauge sectors and their common moduli spaces",
    paperClaim .fiveStateCalculation .fiveStateCalculation .intermediate
      "1908-1969"
      "match momentum, winding, and instanton or soliton masses with instanton-winding exchange"
      .reconstructedStep,
    paperClaim .fiveStateResult .fiveStateResult .mainConclusion
      "1829-1969" "establish the detailed three-sector state and spectrum match",

    paperClaim .fiveResolutionInterpretation .fiveResolutionInterpretation
      .intermediate "1801-1828; 1961-1969"
      "interpret scaling plus state matching as an effective strong-coupling description",
    paperClaim .fiveResolutionResult .fiveResolutionResult .mainConclusion
      "1762-1969"
      "conditionally resolve the five-dimensional puzzle by the large-circle Type IIB description",

    paperClaim .fourSDualityLocalSetup .fourSDualityLocalSetup .setupPremise
      "1970-2027"
      "select the two-torus dualities and retain failure of the direct four-dimensional strong-coupling limit",
    paperClaim .fourSDualityCalculation .fourSDualityCalculation
      .intermediate "2027-2088"
      "show that string-string duality preserves U, exchanges S and T, and conditionally transfers T-duality to S-duality including the orbifold extension"
      .reconstructedStep,
    paperClaim .fourSDualityResult .fourSDualityResult .mainConclusion
      "1970-2088"
      "conditionally derive four-dimensional S-duality while retaining the failed direct limit",

    paperClaim .gaugeLocalSetup .gaugeLocalSetup .setupPremise "2090-2119"
      "select a heterotic ADE enhancement and the corresponding Type IIA K3 locus",
    paperClaim .gaugeCalculation .gaugeCalculation .intermediate "2107-2189"
      "identify collapsed negative-two cycles, Dynkin intersections, root lattices, and the enhanced locus"
      .reconstructedStep,
    paperClaim .gaugeLimitOrder .gaugeLimitOrder .intermediate "2189-2199"
      "retain that weak-coupling and orbifold-singularity limits do not commute",
    paperClaim .gaugeMechanismOpen .gaugeMechanismOpen .intermediate
      "2189-2199" "leave the massless charged-state mechanism unresolved",
    paperClaim .gaugeResult .gaugeResult .mainConclusion "2090-2199"
      "establish the qualified ADE locus match with its limit-order and mechanism caveats",

    paperClaim .sevenProposalSetup .sevenProposalSetup .setupPremise
      "2200-2250"
      "match seven-dimensional heterotic moduli with Einstein metrics on K3",
    paperClaim .sevenActionCalculation .sevenActionCalculation .intermediate
      "2252-2285"
      "reduce the eleven-dimensional action and calculate K3 radius and volume scaling"
      .reconstructedStep,
    paperClaim .sevenProposalResult .sevenProposalResult .mainConclusion
      "2200-2285" "support the direct seven-dimensional K3 proposal",

    paperClaim .sevenLimitLocalSetup .sevenLimitLocalSetup .setupPremise
      "2286-2315"
      "select the ordered limit: decompactify the heterotic circle first, then increase the seven-dimensional coupling",
    paperClaim .scaledK3Assumption .scaledK3Assumption .setupPremise
      "2397-2411"
      "assume the flat-space Type IIA strong-coupling formulas apply to the sufficiently scaled K3",
    paperClaim .sevenLimitCalculation .sevenLimitCalculation .intermediate
      "2315-2455"
      "derive V=r1^2, the divergent Type IIA coupling, r1-independent eleven-dimensional K3 volume, and emergent seven-dimensional Lorentz invariance"
      .reconstructedStep,
    paperClaim .sevenLimitResult .sevenLimitResult .mainConclusion
      "2433-2455"
      "conditionally derive eleven-dimensional supergravity on R7 times K3 from six-dimensional duality",

    paperClaim .typeISetup .typeISetup .setupPremise "2456-2492"
      "compare ten-dimensional SO(32) heterotic and Type I descriptions",
    paperClaim .typeIConjecture .typeIConjecture .setupPremise "2471-2510"
      "speculatively conjecture heterotic/Type I duality",
    paperClaim .typeICalculation .typeICalculation .intermediate "2492-2558"
      "match action scaling, perform the unusual Type I T-duality, and distinguish dimensions nine, eight, and below eight"
      .reconstructedStep,
    paperClaim .typeISpinorOpen .typeISpinorOpen .intermediate "2468-2476"
      "leave the heterotic SO(32) spinor states absent from the elementary Type I spectrum",
    paperClaim .typeIE8Open .typeIE8Open .intermediate
      "207-213; 2458-2561" "provide no ten-dimensional E8 x E8 dual",
    paperClaim .typeIResult .typeIResult .mainConclusion "2471-2561"
      "retain only the qualified SO(32) Type I proposal and its dimensional limitations",

    paperClaim .scopeAssessment .scopeAssessment .intermediate
      "92-100; 657-671; 735-812; 1004-1010; 1323-1330; 2456-2561"
      "leave the fundamental eleven-dimensional theory, exact dualities, three-dimensional and non-BPS dynamics, RR existence proof, membrane evidence, and remaining heterotic limits unresolved",
    paperClaim .completeResult .completeResult .mainConclusion
      "77-213; 220-2561" "complete qualified paper synthesis"
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateIIBSetup, premises := [], conclusion := .iibSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .assumeIIBConjecture, premises := [], conclusion := .iibConjecture,
      inference := .introduce, justification := .conjecture },
    { id := .supplyIIBCalculation, premises := [],
      conclusion := .iibCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIIBResult,
      premises := [.iibSetup, .iibConjecture, .iibCalculation],
      conclusion := .iibResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRRChargeSetup, premises := [],
      conclusion := .rrChargeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assumeRRSeed, premises := [], conclusion := .rrSeedAssumption,
      inference := .introduce, justification := .authorExpectation },
    { id := .supplyRRChargeCalculation, premises := [],
      conclusion := .rrChargeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainRRCompletionExpectation, premises := [],
      conclusion := .rrCompletionExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveRRChargeResult,
      premises := [.rrChargeSetup, .rrSeedAssumption,
        .rrChargeCalculation, .rrCompletionExpectation],
      conclusion := .rrChargeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyRRTowerCalculation, premises := [],
      conclusion := .rrTowerCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRRTowerResult,
      premises := [.rrChargeResult, .rrTowerCalculation],
      conclusion := .rrTowerResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainRRTowerFormulaPackage,
      premises := [.rrTowerResult],
      conclusion := .rrTowerFormulaPackage, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplySpectrumCalculation, premises := [],
      conclusion := .spectrumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplySpectrumInterpretation, premises := [],
      conclusion := .spectrumInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSpectrumResult,
      premises := [.rrTowerResult, .spectrumCalculation,
        .spectrumInterpretation], conclusion := .spectrumResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateKaluzaKleinLocalSetup, premises := [],
      conclusion := .kaluzaKleinLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyKaluzaKleinCalculation, premises := [],
      conclusion := .kaluzaKleinCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyKaluzaKleinInterpretation, premises := [],
      conclusion := .kaluzaKleinInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveKaluzaKleinResult,
      premises := [.rrTowerResult, .spectrumResult,
        .kaluzaKleinLocalSetup, .kaluzaKleinCalculation,
        .kaluzaKleinInterpretation], conclusion := .kaluzaKleinResult,
      inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .stateRadiusLocalSetup, premises := [],
      conclusion := .radiusLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRadiusCalculation, premises := [],
      conclusion := .radiusCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyRadiusInterpretation, premises := [],
      conclusion := .radiusInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveRadiusResult,
      premises := [.kaluzaKleinResult, .radiusLocalSetup,
        .radiusCalculation, .radiusInterpretation],
      conclusion := .radiusResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLowerUDualityLocalSetup, premises := [],
      conclusion := .lowerUDualityLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assumeLowerDynamics, premises := [],
      conclusion := .lowerDynamicsAssumption, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyLowerUDualityCalculation, premises := [],
      conclusion := .lowerUDualityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLowerUDualityResult,
      premises := [.iibResult, .radiusResult, .lowerUDualityLocalSetup,
        .lowerDynamicsAssumption, .lowerUDualityCalculation],
      conclusion := .lowerUDualityResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyInfinityCalculation, premises := [],
      conclusion := .infinityCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveInfinityResult,
      premises := [.lowerUDualityResult, .infinityCalculation],
      conclusion := .infinityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplySevenTypeIICalculation, premises := [],
      conclusion := .sevenTypeIICalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSevenTypeIIResult,
      premises := [.infinityResult, .sevenTypeIICalculation],
      conclusion := .sevenTypeIIResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePartiallySaturatedLocalSetup, premises := [],
      conclusion := .partiallySaturatedLocalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyPartiallySaturatedCalculation, premises := [],
      conclusion := .partiallySaturatedCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .derivePartiallySaturatedResult,
      premises := [.sevenTypeIIResult, .partiallySaturatedLocalSetup,
        .partiallySaturatedCalculation],
      conclusion := .partiallySaturatedResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyGeneralTypeIICalculation, premises := [],
      conclusion := .generalTypeIICalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveGeneralTypeIIResult,
      premises := [.infinityResult, .sevenTypeIIResult,
        .partiallySaturatedResult, .generalTypeIICalculation],
      conclusion := .generalTypeIIResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHeteroticPuzzleSetup, premises := [],
      conclusion := .heteroticPuzzleSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyHeteroticPuzzleCalculation, premises := [],
      conclusion := .heteroticPuzzleCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .assessHeteroticPuzzle, premises := [],
      conclusion := .heteroticPuzzleAssessment,
      inference := .obstruction, justification := .openObligation },
    { id := .deriveHeteroticPuzzleResult,
      premises := [.heteroticPuzzleSetup, .heteroticPuzzleCalculation,
        .heteroticPuzzleAssessment], conclusion := .heteroticPuzzleResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSixDualitySetup, premises := [],
      conclusion := .sixDualitySetup, inference := .introduce,
      justification := .importedResult },
    { id := .assumeSixDualityConjecture, premises := [],
      conclusion := .sixDualityConjecture,
      inference := .introduce, justification := .conjecture },
    { id := .supplySixDualityCalculation, premises := [],
      conclusion := .sixDualityCalculation,
      inference := .reduction, justification := .paperDerivation },
    { id := .deriveSixDualityResult,
      premises := [.sixDualitySetup, .sixDualityConjecture,
        .sixDualityCalculation], conclusion := .sixDualityResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFiveScalingLocalSetup, premises := [],
      conclusion := .fiveScalingLocalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyFiveScalingCalculation, premises := [],
      conclusion := .fiveScalingCalculation,
      inference := .reduction, justification := .paperDerivation },
    { id := .deriveFiveScalingResult,
      premises := [.heteroticPuzzleResult, .sixDualityResult,
        .fiveScalingLocalSetup, .fiveScalingCalculation],
      conclusion := .fiveScalingResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFiveStateLocalSetup, premises := [],
      conclusion := .fiveStateLocalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyFiveStateCalculation, premises := [],
      conclusion := .fiveStateCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveFiveStateResult,
      premises := [.fiveScalingResult, .fiveStateLocalSetup,
        .fiveStateCalculation], conclusion := .fiveStateResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyFiveResolutionInterpretation, premises := [],
      conclusion := .fiveResolutionInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveFiveResolutionResult,
      premises := [.fiveScalingResult, .fiveStateResult,
        .fiveResolutionInterpretation],
      conclusion := .fiveResolutionResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateFourSDualityLocalSetup, premises := [],
      conclusion := .fourSDualityLocalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyFourSDualityCalculation, premises := [],
      conclusion := .fourSDualityCalculation,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveFourSDualityResult,
      premises := [.sixDualityResult, .fourSDualityLocalSetup,
        .fourSDualityCalculation], conclusion := .fourSDualityResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGaugeLocalSetup, premises := [],
      conclusion := .gaugeLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGaugeCalculation, premises := [],
      conclusion := .gaugeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainGaugeLimitOrder, premises := [],
      conclusion := .gaugeLimitOrder, inference := .obstruction,
      justification := .paperDerivation },
    { id := .retainGaugeMechanismOpen, premises := [],
      conclusion := .gaugeMechanismOpen, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveGaugeResult,
      premises := [.sixDualityResult, .gaugeLocalSetup,
        .gaugeCalculation, .gaugeLimitOrder, .gaugeMechanismOpen],
      conclusion := .gaugeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSevenProposalSetup, premises := [],
      conclusion := .sevenProposalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplySevenActionCalculation, premises := [],
      conclusion := .sevenActionCalculation,
      inference := .reduction, justification := .paperDerivation },
    { id := .deriveSevenProposalResult,
      premises := [.sevenProposalSetup, .sevenActionCalculation],
      conclusion := .sevenProposalResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSevenLimitLocalSetup, premises := [],
      conclusion := .sevenLimitLocalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .assumeScaledK3Applicability, premises := [],
      conclusion := .scaledK3Assumption,
      inference := .introduce, justification := .authorExpectation },
    { id := .supplySevenLimitCalculation, premises := [],
      conclusion := .sevenLimitCalculation,
      inference := .reduction, justification := .paperDerivation },
    { id := .deriveSevenLimitResult,
      premises := [.sixDualityResult, .radiusResult,
        .sevenProposalResult, .sevenLimitLocalSetup,
        .scaledK3Assumption, .sevenLimitCalculation],
      conclusion := .sevenLimitResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTypeISetup, premises := [], conclusion := .typeISetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .assumeTypeIConjecture, premises := [],
      conclusion := .typeIConjecture,
      inference := .introduce, justification := .conjecture },
    { id := .supplyTypeICalculation, premises := [],
      conclusion := .typeICalculation,
      inference := .reduction, justification := .paperDerivation },
    { id := .retainTypeISpinorOpen, premises := [],
      conclusion := .typeISpinorOpen,
      inference := .obstruction, justification := .openObligation },
    { id := .retainTypeIE8Open, premises := [],
      conclusion := .typeIE8Open,
      inference := .obstruction, justification := .openObligation },
    { id := .deriveTypeIResult,
      premises := [.typeISetup, .typeIConjecture, .typeICalculation,
        .typeISpinorOpen, .typeIE8Open], conclusion := .typeIResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .recordScopeAssessment, premises := [],
      conclusion := .scopeAssessment,
      inference := .obstruction, justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.iibResult, .rrChargeResult, .rrTowerResult,
        .spectrumResult, .kaluzaKleinResult, .radiusResult,
        .lowerUDualityResult, .infinityResult, .sevenTypeIIResult,
        .partiallySaturatedResult, .generalTypeIIResult,
        .heteroticPuzzleResult, .sixDualityResult, .fiveScalingResult,
        .fiveStateResult, .fiveResolutionResult, .fourSDualityResult,
        .gaugeResult, .sevenProposalResult, .sevenLimitResult,
        .typeIResult, .scopeAssessment],
      conclusion := .completeResult,
      inference := .logicalComposition, justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateIIBSetup => [originalPaper "220-244" "Type IIB supergravity symmetry"]
  | .assumeIIBConjecture => [originalPaper "230-244" "exact SL(2,Z) conjecture"]
  | .supplyIIBCalculation => [originalPaper "244-263" "U-duality generation"]
  | .deriveIIBResult => [originalPaper "244-277" "conditional Type IIB result"]
  | .stateRRChargeSetup => [originalPaper "284-409" "RR charge and BPS setup"]
  | .assumeRRSeed => [originalPaper "390-423" "nonzero charged BPS-state assumption"]
  | .supplyRRChargeCalculation => [originalPaper "423-459" "charge conservation and quantization"]
  | .retainRRCompletionExpectation => [originalPaper "459-488" "all-charge black-hole quantization expectation"]
  | .deriveRRChargeResult => [originalPaper "409-488" "RR charge provenance"]
  | .supplyRRTowerCalculation => [originalPaper "320-528" "RR/BPS mass formulas and protected strong-coupling continuation"]
  | .deriveRRTowerResult => [originalPaper "371-528" "protected RR tower with selected mass formulas"]
  | .retainRRTowerFormulaPackage =>
      [originalPaper "320-528" "selected RR/BPS mass formula package"]
  | .supplySpectrumCalculation => [originalPaper "459-548" "RR spectrum scaling and multiplicity"]
  | .supplySpectrumInterpretation => [originalPaper "528-577" "spectrum interpretation"]
  | .deriveSpectrumResult => [originalPaper "488-577" "sparse strong-coupling spectrum"]
  | .stateKaluzaKleinLocalSetup => [originalPaper "538-577" "circle compactification setup"]
  | .supplyKaluzaKleinCalculation => [originalPaper "538-572" "Kaluza-Klein tower match"]
  | .supplyKaluzaKleinInterpretation => [originalPaper "565-577" "state and origin interpretation"]
  | .deriveKaluzaKleinResult => [originalPaper "565-577; 657-664" "eleven-dimensional origin evidence"]
  | .stateRadiusLocalSetup => [originalPaper "578-608" "eleven-dimensional reduction"]
  | .supplyRadiusCalculation => [originalPaper "588-632" "Weyl and radius calculation"]
  | .supplyRadiusInterpretation => [originalPaper "634-667" "large-radius interpretation"]
  | .deriveRadiusResult => [originalPaper "634-671" "conditional Type IIA limit"]
  | .stateLowerUDualityLocalSetup => [originalPaper "672-751" "lower-dimensional U-duality setup"]
  | .assumeLowerDynamics => [originalPaper "735-760" "smallest-mass dynamical assumption"]
  | .supplyLowerUDualityCalculation => [originalPaper "751-856" "central-charge mass framework"]
  | .deriveLowerUDualityResult => [originalPaper "672-856" "conditional mass framework"]
  | .supplyInfinityCalculation => [originalPaper "856-970" "maximally split infinity reduction"]
  | .deriveInfinityResult => [originalPaper "856-970" "boundary reduction result"]
  | .supplySevenTypeIICalculation => [originalPaper "1062-1254" "SL(5) degeneration calculation"]
  | .deriveSevenTypeIIResult => [originalPaper "1062-1254" "seven-dimensional classification"]
  | .statePartiallySaturatedLocalSetup => [originalPaper "1256-1303" "partially saturated state setup"]
  | .supplyPartiallySaturatedCalculation => [originalPaper "1256-1330" "partially saturated mass comparison"]
  | .derivePartiallySaturatedResult => [originalPaper "1303-1330" "partially saturated assessment"]
  | .supplyGeneralTypeIICalculation => [originalPaper "1331-1505" "Dynkin and E7 classification"]
  | .deriveGeneralTypeIIResult => [originalPaper "1331-1505" "general Type II result"]
  | .stateHeteroticPuzzleSetup => [originalPaper "1506-1578" "five-dimensional instanton setup"]
  | .supplyHeteroticPuzzleCalculation => [originalPaper "1520-1588" "instanton current and mass calculation"]
  | .assessHeteroticPuzzle => [originalPaper "1578-1622" "collective-coordinate obstruction"]
  | .deriveHeteroticPuzzleResult => [originalPaper "1578-1622" "unresolved heterotic puzzle"]
  | .stateSixDualitySetup => [originalPaper "1624-1648" "six-dimensional matching setup"]
  | .assumeSixDualityConjecture => [originalPaper "1628-1668" "string-string conjecture"]
  | .supplySixDualityCalculation => [originalPaper "1697-1761" "low-energy action map"]
  | .deriveSixDualityResult => [originalPaper "1647-1761" "qualified six-dimensional duality"]
  | .stateFiveScalingLocalSetup => [originalPaper "1762-1787" "circle reduction setup"]
  | .supplyFiveScalingCalculation => [originalPaper "1787-1828" "five-dimensional scaling calculation"]
  | .deriveFiveScalingResult => [originalPaper "1787-1828" "large-circle Type IIB scaling"]
  | .stateFiveStateLocalSetup => [originalPaper "1829-1910" "five-dimensional state sectors"]
  | .supplyFiveStateCalculation => [originalPaper "1908-1969" "three-sector mass and state match"]
  | .deriveFiveStateResult => [originalPaper "1829-1969" "detailed state matching"]
  | .supplyFiveResolutionInterpretation => [originalPaper "1801-1828; 1961-1969" "effective-description interpretation"]
  | .deriveFiveResolutionResult => [originalPaper "1762-1969" "five-dimensional resolution"]
  | .stateFourSDualityLocalSetup => [originalPaper "1970-2027" "two-torus and direct-limit setup"]
  | .supplyFourSDualityCalculation => [originalPaper "2027-2088" "S/T exchange calculation"]
  | .deriveFourSDualityResult => [originalPaper "1970-2088" "conditional four-dimensional S-duality"]
  | .stateGaugeLocalSetup => [originalPaper "2090-2119" "enhanced gauge setup"]
  | .supplyGaugeCalculation => [originalPaper "2107-2189" "collapsed-cycle and lattice calculation"]
  | .retainGaugeLimitOrder => [originalPaper "2189-2199" "noncommuting limits"]
  | .retainGaugeMechanismOpen => [originalPaper "2189-2199" "missing massless-state mechanism"]
  | .deriveGaugeResult => [originalPaper "2090-2199" "qualified enhancement result"]
  | .stateSevenProposalSetup => [originalPaper "2200-2250" "seven-dimensional moduli setup"]
  | .supplySevenActionCalculation => [originalPaper "2252-2285" "K3 action and scaling calculation"]
  | .deriveSevenProposalResult => [originalPaper "2200-2285" "seven-dimensional proposal"]
  | .stateSevenLimitLocalSetup => [originalPaper "2286-2315" "ordered limit setup"]
  | .assumeScaledK3Applicability => [originalPaper "2397-2411" "scaled-K3 applicability assumption"]
  | .supplySevenLimitCalculation => [originalPaper "2315-2455" "ordered-limit calculation"]
  | .deriveSevenLimitResult => [originalPaper "2433-2455" "derived K3 limit"]
  | .stateTypeISetup => [originalPaper "2456-2492" "heterotic and Type I setup"]
  | .assumeTypeIConjecture => [originalPaper "2471-2510" "heterotic/Type I conjecture"]
  | .supplyTypeICalculation => [originalPaper "2492-2558" "action and dimension analysis"]
  | .retainTypeISpinorOpen => [originalPaper "2468-2476" "missing Type I spinor states"]
  | .retainTypeIE8Open => [originalPaper "207-213; 2458-2561" "E8 x E8 gap"]
  | .deriveTypeIResult => [originalPaper "2471-2561" "qualified Type I proposal"]
  | .recordScopeAssessment => [originalPaper "92-100; 657-671; 735-812; 1004-1010; 1323-1330; 2456-2561" "open scope"]
  | .assembleCompleteResult => [originalPaper "77-213; 220-2561" "complete paper synthesis"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "String theory dynamics in various dimensions (1995)"
    sources := [originalPaper "77-2561" "complete original author TeX"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def iibRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .typeIIBDuality, kind := .conjecturalTypeIIBDuality,
    dependsOn := [],
    steps := [.stateIIBSetup, .assumeIIBConjecture,
      .supplyIIBCalculation, .deriveIIBResult],
    outputs := [.iibResult] }

def rrChargeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ramondRamondChargeProvenance,
    kind := .ramondRamondChargeQuantization, dependsOn := [],
    steps := [.stateRRChargeSetup, .assumeRRSeed,
      .supplyRRChargeCalculation, .retainRRCompletionExpectation,
      .deriveRRChargeResult], outputs := [.rrChargeResult] }

def rrTowerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ramondRamondTower, kind := .protectedRamondRamondTower,
    dependsOn := [.ramondRamondChargeProvenance],
    steps := [.supplyRRTowerCalculation, .deriveRRTowerResult,
      .retainRRTowerFormulaPackage],
    outputs := [.rrTowerFormulaPackage, .rrTowerResult] }

def spectrumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .strongCouplingSpectrum, kind := .sparseStrongCouplingSpectrum,
    dependsOn := [.ramondRamondTower],
    steps := [.supplySpectrumCalculation,
      .supplySpectrumInterpretation, .deriveSpectrumResult],
    outputs := [.spectrumResult] }

def kaluzaKleinRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .kaluzaKleinIdentification,
    kind := .nonperturbativeKaluzaKleinIdentification,
    dependsOn := [.ramondRamondTower, .strongCouplingSpectrum],
    steps := [.stateKaluzaKleinLocalSetup,
      .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
      .deriveKaluzaKleinResult], outputs := [.kaluzaKleinResult] }

def radiusRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .strongCouplingRadius,
    kind := .paperLocalDecompactificationCalculation,
    dependsOn := [.kaluzaKleinIdentification],
    steps := [.stateRadiusLocalSetup, .supplyRadiusCalculation,
      .supplyRadiusInterpretation, .deriveRadiusResult],
    outputs := [.radiusResult] }

def lowerUDualityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowerDimensionalUDuality,
    kind := .lowerDimensionalUDualityMassFramework,
    dependsOn := [.typeIIBDuality, .strongCouplingRadius],
    steps := [.stateLowerUDualityLocalSetup, .assumeLowerDynamics,
      .supplyLowerUDualityCalculation, .deriveLowerUDualityResult],
    outputs := [.lowerUDualityResult] }

def infinityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .moduliInfinityReduction,
    kind := .maximallySplitBoundaryReduction,
    dependsOn := [.lowerDimensionalUDuality],
    steps := [.supplyInfinityCalculation, .deriveInfinityResult],
    outputs := [.infinityResult] }

def sevenTypeIIRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sevenDimensionalTypeII,
    kind := .explicitSevenDimensionalClassification,
    dependsOn := [.moduliInfinityReduction],
    steps := [.supplySevenTypeIICalculation, .deriveSevenTypeIIResult],
    outputs := [.sevenTypeIIResult] }

def partiallySaturatedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .partiallySaturatedStates,
    kind := .partiallySaturatedStateTest,
    dependsOn := [.sevenDimensionalTypeII],
    steps := [.statePartiallySaturatedLocalSetup,
      .supplyPartiallySaturatedCalculation,
      .derivePartiallySaturatedResult],
    outputs := [.partiallySaturatedResult] }

def generalTypeIIRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowerDimensionalTypeII,
    kind := .generalDynkinDegenerationClassification,
    dependsOn := [.moduliInfinityReduction, .sevenDimensionalTypeII,
      .partiallySaturatedStates],
    steps := [.supplyGeneralTypeIICalculation,
      .deriveGeneralTypeIIResult], outputs := [.generalTypeIIResult] }

def heteroticPuzzleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heteroticFivePuzzle,
    kind := .unresolvedHeteroticInstantonSector, dependsOn := [],
    steps := [.stateHeteroticPuzzleSetup,
      .supplyHeteroticPuzzleCalculation, .assessHeteroticPuzzle,
      .deriveHeteroticPuzzleResult], outputs := [.heteroticPuzzleResult] }

def sixDualityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sixDimensionalStringDuality,
    kind := .conjecturalStringStringDuality, dependsOn := [],
    steps := [.stateSixDualitySetup, .assumeSixDualityConjecture,
      .supplySixDualityCalculation, .deriveSixDualityResult],
    outputs := [.sixDualityResult] }

def fiveScalingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heteroticFiveScaling, kind := .fiveDimensionalScalingLimit,
    dependsOn := [.heteroticFivePuzzle, .sixDimensionalStringDuality],
    steps := [.stateFiveScalingLocalSetup,
      .supplyFiveScalingCalculation, .deriveFiveScalingResult],
    outputs := [.fiveScalingResult] }

def fiveStateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heteroticFiveStateMatching,
    kind := .fiveDimensionalChargeSectorMatch,
    dependsOn := [.heteroticFiveScaling],
    steps := [.stateFiveStateLocalSetup, .supplyFiveStateCalculation,
      .deriveFiveStateResult], outputs := [.fiveStateResult] }

def fiveResolutionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heteroticFiveResolution,
    kind := .fiveDimensionalDualDescription,
    dependsOn := [.heteroticFiveScaling, .heteroticFiveStateMatching],
    steps := [.supplyFiveResolutionInterpretation,
      .deriveFiveResolutionResult], outputs := [.fiveResolutionResult] }

def fourSDualityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fourDimensionalSDuality,
    kind := .conditionalFourDimensionalSDuality,
    dependsOn := [.sixDimensionalStringDuality],
    steps := [.stateFourSDualityLocalSetup,
      .supplyFourSDualityCalculation, .deriveFourSDualityResult],
    outputs := [.fourSDualityResult] }

def gaugeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .enhancedGaugeSymmetry, kind := .qualifiedEnhancedGaugeMatch,
    dependsOn := [.sixDimensionalStringDuality],
    steps := [.stateGaugeLocalSetup, .supplyGaugeCalculation,
      .retainGaugeLimitOrder, .retainGaugeMechanismOpen,
      .deriveGaugeResult], outputs := [.gaugeResult] }

def sevenProposalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heteroticSevenProposal, kind := .sevenDimensionalK3Proposal,
    dependsOn := [],
    steps := [.stateSevenProposalSetup, .supplySevenActionCalculation,
      .deriveSevenProposalResult], outputs := [.sevenProposalResult] }

def sevenLimitRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heteroticSevenLimit, kind := .orderedSevenDimensionalK3Limit,
    dependsOn := [.sixDimensionalStringDuality, .strongCouplingRadius,
      .heteroticSevenProposal],
    steps := [.stateSevenLimitLocalSetup, .assumeScaledK3Applicability,
      .supplySevenLimitCalculation, .deriveSevenLimitResult],
    outputs := [.sevenLimitResult] }

def typeIRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heteroticTypeIProposal, kind := .qualifiedHeteroticTypeIDuality,
    dependsOn := [],
    steps := [.stateTypeISetup, .assumeTypeIConjecture,
      .supplyTypeICalculation, .retainTypeISpinorOpen,
      .retainTypeIE8Open, .deriveTypeIResult], outputs := [.typeIResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .unresolvedScope, dependsOn := [],
    steps := [.recordScopeAssessment], outputs := [.scopeAssessment] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperSynthesis,
    dependsOn := [.typeIIBDuality, .ramondRamondChargeProvenance,
      .ramondRamondTower, .strongCouplingSpectrum,
      .kaluzaKleinIdentification, .strongCouplingRadius,
      .lowerDimensionalUDuality, .moduliInfinityReduction,
      .sevenDimensionalTypeII, .partiallySaturatedStates,
      .lowerDimensionalTypeII, .heteroticFivePuzzle,
      .sixDimensionalStringDuality, .heteroticFiveScaling,
      .heteroticFiveStateMatching, .heteroticFiveResolution,
      .fourDimensionalSDuality, .enhancedGaugeSymmetry,
      .heteroticSevenProposal, .heteroticSevenLimit,
      .heteroticTypeIProposal, .scope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [iibRoute, rrChargeRoute, rrTowerRoute, spectrumRoute,
    kaluzaKleinRoute, radiusRoute, lowerUDualityRoute, infinityRoute,
    sevenTypeIIRoute, partiallySaturatedRoute, generalTypeIIRoute,
    heteroticPuzzleRoute, sixDualityRoute, fiveScalingRoute,
    fiveStateRoute, fiveResolutionRoute, fourSDualityRoute, gaugeRoute,
    sevenProposalRoute, sevenLimitRoute, typeIRoute, scopeRoute,
    completeRoute]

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
    iibRoute.dependsOn = [] ∧
      rrChargeRoute.dependsOn = [] ∧
      rrTowerRoute.dependsOn = [.ramondRamondChargeProvenance] ∧
      spectrumRoute.dependsOn = [.ramondRamondTower] ∧
      kaluzaKleinRoute.dependsOn =
        [.ramondRamondTower, .strongCouplingSpectrum] ∧
      radiusRoute.dependsOn = [.kaluzaKleinIdentification] ∧
      lowerUDualityRoute.dependsOn =
        [.typeIIBDuality, .strongCouplingRadius] ∧
      infinityRoute.dependsOn = [.lowerDimensionalUDuality] ∧
      sevenTypeIIRoute.dependsOn = [.moduliInfinityReduction] ∧
      partiallySaturatedRoute.dependsOn = [.sevenDimensionalTypeII] ∧
      generalTypeIIRoute.dependsOn =
        [.moduliInfinityReduction, .sevenDimensionalTypeII,
          .partiallySaturatedStates] ∧
      heteroticPuzzleRoute.dependsOn = [] ∧
      sixDualityRoute.dependsOn = [] ∧
      fiveScalingRoute.dependsOn =
        [.heteroticFivePuzzle, .sixDimensionalStringDuality] ∧
      fiveStateRoute.dependsOn = [.heteroticFiveScaling] ∧
      fiveResolutionRoute.dependsOn =
        [.heteroticFiveScaling, .heteroticFiveStateMatching] ∧
      fourSDualityRoute.dependsOn = [.sixDimensionalStringDuality] ∧
      gaugeRoute.dependsOn = [.sixDimensionalStringDuality] ∧
      sevenProposalRoute.dependsOn = [] ∧
      sevenLimitRoute.dependsOn =
        [.sixDimensionalStringDuality, .strongCouplingRadius,
          .heteroticSevenProposal] ∧
      typeIRoute.dependsOn = [] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.typeIIBDuality, .ramondRamondChargeProvenance,
          .ramondRamondTower, .strongCouplingSpectrum,
          .kaluzaKleinIdentification, .strongCouplingRadius,
          .lowerDimensionalUDuality, .moduliInfinityReduction,
          .sevenDimensionalTypeII, .partiallySaturatedStates,
          .lowerDimensionalTypeII, .heteroticFivePuzzle,
          .sixDimensionalStringDuality, .heteroticFiveScaling,
          .heteroticFiveStateMatching, .heteroticFiveResolution,
          .fourDimensionalSDuality, .enhancedGaugeSymmetry,
          .heteroticSevenProposal, .heteroticSevenLimit,
          .heteroticTypeIProposal, .scope] := by
  native_decide

def contractSteps : List (StepId × ClaimId) :=
  [(.supplyIIBCalculation, .iibCalculation),
   (.supplyRRChargeCalculation, .rrChargeCalculation),
   (.supplyRRTowerCalculation, .rrTowerCalculation),
   (.supplySpectrumCalculation, .spectrumCalculation),
   (.supplySpectrumInterpretation, .spectrumInterpretation),
   (.supplyKaluzaKleinCalculation, .kaluzaKleinCalculation),
   (.supplyKaluzaKleinInterpretation, .kaluzaKleinInterpretation),
   (.supplyRadiusCalculation, .radiusCalculation),
   (.supplyRadiusInterpretation, .radiusInterpretation),
   (.supplyLowerUDualityCalculation, .lowerUDualityCalculation),
   (.supplyInfinityCalculation, .infinityCalculation),
   (.supplySevenTypeIICalculation, .sevenTypeIICalculation),
   (.supplyPartiallySaturatedCalculation, .partiallySaturatedCalculation),
   (.supplyGeneralTypeIICalculation, .generalTypeIICalculation),
   (.supplyHeteroticPuzzleCalculation, .heteroticPuzzleCalculation),
   (.assessHeteroticPuzzle, .heteroticPuzzleAssessment),
   (.supplySixDualityCalculation, .sixDualityCalculation),
   (.supplyFiveScalingCalculation, .fiveScalingCalculation),
   (.supplyFiveStateCalculation, .fiveStateCalculation),
   (.supplyFiveResolutionInterpretation, .fiveResolutionInterpretation),
   (.supplyFourSDualityCalculation, .fourSDualityCalculation),
   (.supplyGaugeCalculation, .gaugeCalculation),
   (.supplySevenActionCalculation, .sevenActionCalculation),
   (.supplySevenLimitCalculation, .sevenLimitCalculation),
   (.supplyTypeICalculation, .typeICalculation)]

def isIndependentContract : StepId × ClaimId -> Bool
  | (stepId, claimId) =>
      match argument.stepRule? stepId with
      | some ([], conclusion) => conclusion == claimId
      | _ => false

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    contractSteps.all isIndependentContract = true := by
  native_decide

def setupAssumptionAndScopeSteps : List (StepId × ClaimId) :=
  [(.stateIIBSetup, .iibSetup),
   (.assumeIIBConjecture, .iibConjecture),
   (.stateRRChargeSetup, .rrChargeSetup),
   (.assumeRRSeed, .rrSeedAssumption),
   (.retainRRCompletionExpectation, .rrCompletionExpectation),
   (.stateKaluzaKleinLocalSetup, .kaluzaKleinLocalSetup),
   (.stateRadiusLocalSetup, .radiusLocalSetup),
   (.stateLowerUDualityLocalSetup, .lowerUDualityLocalSetup),
   (.assumeLowerDynamics, .lowerDynamicsAssumption),
   (.statePartiallySaturatedLocalSetup, .partiallySaturatedLocalSetup),
   (.stateHeteroticPuzzleSetup, .heteroticPuzzleSetup),
   (.stateSixDualitySetup, .sixDualitySetup),
   (.assumeSixDualityConjecture, .sixDualityConjecture),
   (.stateFiveScalingLocalSetup, .fiveScalingLocalSetup),
   (.stateFiveStateLocalSetup, .fiveStateLocalSetup),
   (.stateFourSDualityLocalSetup, .fourSDualityLocalSetup),
   (.stateGaugeLocalSetup, .gaugeLocalSetup),
   (.retainGaugeLimitOrder, .gaugeLimitOrder),
   (.retainGaugeMechanismOpen, .gaugeMechanismOpen),
   (.stateSevenProposalSetup, .sevenProposalSetup),
   (.stateSevenLimitLocalSetup, .sevenLimitLocalSetup),
   (.assumeScaledK3Applicability, .scaledK3Assumption),
   (.stateTypeISetup, .typeISetup),
   (.assumeTypeIConjecture, .typeIConjecture),
   (.retainTypeISpinorOpen, .typeISpinorOpen),
   (.retainTypeIE8Open, .typeIE8Open),
   (.recordScopeAssessment, .scopeAssessment)]

theorem setups_assumptions_open_obligations_and_scope_are_independent_hypotheses :
    setupAssumptionAndScopeSteps.all isIndependentContract = true := by
  native_decide

theorem local_setups_and_scope_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateKaluzaKleinLocalSetup =
        some ([], .kaluzaKleinLocalSetup) ∧
      argument.stepRule? .stateFiveStateLocalSetup =
        some ([], .fiveStateLocalSetup) ∧
      argument.stepRule? .stateSevenLimitLocalSetup =
        some ([], .sevenLimitLocalSetup) ∧
      argument.stepRule? .recordScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem result_steps_apply_certified_outputs_and_independent_contracts :
    argument.stepRule? .deriveIIBResult =
        some ([.iibSetup, .iibConjecture, .iibCalculation],
          .iibResult) ∧
      argument.stepRule? .deriveRRChargeResult =
        some ([.rrChargeSetup, .rrSeedAssumption,
          .rrChargeCalculation, .rrCompletionExpectation],
          .rrChargeResult) ∧
      argument.stepRule? .deriveRRTowerResult =
        some ([.rrChargeResult, .rrTowerCalculation], .rrTowerResult) ∧
      argument.stepRule? .deriveSpectrumResult =
        some ([.rrTowerResult, .spectrumCalculation,
          .spectrumInterpretation], .spectrumResult) ∧
      argument.stepRule? .deriveKaluzaKleinResult =
        some ([.rrTowerResult, .spectrumResult,
          .kaluzaKleinLocalSetup, .kaluzaKleinCalculation,
          .kaluzaKleinInterpretation], .kaluzaKleinResult) ∧
      argument.stepRule? .deriveRadiusResult =
        some ([.kaluzaKleinResult, .radiusLocalSetup,
          .radiusCalculation, .radiusInterpretation], .radiusResult) ∧
      argument.stepRule? .deriveLowerUDualityResult =
        some ([.iibResult, .radiusResult, .lowerUDualityLocalSetup,
          .lowerDynamicsAssumption, .lowerUDualityCalculation],
          .lowerUDualityResult) ∧
      argument.stepRule? .deriveInfinityResult =
        some ([.lowerUDualityResult, .infinityCalculation],
          .infinityResult) := by
  native_decide

theorem rr_tower_route_exposes_selected_bps_mass_formula_package :
    rrTowerRoute.steps =
        [.supplyRRTowerCalculation, .deriveRRTowerResult,
          .retainRRTowerFormulaPackage] ∧
      rrTowerRoute.outputs = [.rrTowerFormulaPackage, .rrTowerResult] ∧
      argument.stepRule? .retainRRTowerFormulaPackage =
        some ([.rrTowerResult], .rrTowerFormulaPackage) := by
  native_decide

theorem middle_result_steps_apply_certified_outputs_and_independent_contracts :
    argument.stepRule? .deriveSevenTypeIIResult =
        some ([.infinityResult, .sevenTypeIICalculation],
          .sevenTypeIIResult) ∧
      argument.stepRule? .derivePartiallySaturatedResult =
        some ([.sevenTypeIIResult, .partiallySaturatedLocalSetup,
          .partiallySaturatedCalculation], .partiallySaturatedResult) ∧
      argument.stepRule? .deriveGeneralTypeIIResult =
        some ([.infinityResult, .sevenTypeIIResult,
          .partiallySaturatedResult, .generalTypeIICalculation],
          .generalTypeIIResult) ∧
      argument.stepRule? .deriveHeteroticPuzzleResult =
        some ([.heteroticPuzzleSetup, .heteroticPuzzleCalculation,
          .heteroticPuzzleAssessment], .heteroticPuzzleResult) ∧
      argument.stepRule? .deriveSixDualityResult =
        some ([.sixDualitySetup, .sixDualityConjecture,
          .sixDualityCalculation], .sixDualityResult) ∧
      argument.stepRule? .deriveFiveScalingResult =
        some ([.heteroticPuzzleResult, .sixDualityResult,
          .fiveScalingLocalSetup, .fiveScalingCalculation],
          .fiveScalingResult) ∧
      argument.stepRule? .deriveFiveStateResult =
        some ([.fiveScalingResult, .fiveStateLocalSetup,
          .fiveStateCalculation], .fiveStateResult) ∧
      argument.stepRule? .deriveFiveResolutionResult =
        some ([.fiveScalingResult, .fiveStateResult,
          .fiveResolutionInterpretation], .fiveResolutionResult) := by
  native_decide

theorem late_result_steps_apply_certified_outputs_and_independent_contracts :
    argument.stepRule? .deriveFourSDualityResult =
        some ([.sixDualityResult, .fourSDualityLocalSetup,
          .fourSDualityCalculation], .fourSDualityResult) ∧
      argument.stepRule? .deriveGaugeResult =
        some ([.sixDualityResult, .gaugeLocalSetup, .gaugeCalculation,
          .gaugeLimitOrder, .gaugeMechanismOpen], .gaugeResult) ∧
      argument.stepRule? .deriveSevenProposalResult =
        some ([.sevenProposalSetup, .sevenActionCalculation],
          .sevenProposalResult) ∧
      argument.stepRule? .deriveSevenLimitResult =
        some ([.sixDualityResult, .radiusResult,
          .sevenProposalResult, .sevenLimitLocalSetup,
          .scaledK3Assumption, .sevenLimitCalculation],
          .sevenLimitResult) ∧
      argument.stepRule? .deriveTypeIResult =
        some ([.typeISetup, .typeIConjecture, .typeICalculation,
          .typeISpinorOpen, .typeIE8Open], .typeIResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.iibResult, .rrChargeResult, .rrTowerResult,
          .spectrumResult, .kaluzaKleinResult, .radiusResult,
          .lowerUDualityResult, .infinityResult, .sevenTypeIIResult,
          .partiallySaturatedResult, .generalTypeIIResult,
          .heteroticPuzzleResult, .sixDualityResult, .fiveScalingResult,
          .fiveStateResult, .fiveResolutionResult, .fourSDualityResult,
          .gaugeResult, .sevenProposalResult, .sevenLimitResult,
          .typeIResult, .scopeAssessment], .completeResult) := by
  native_decide

theorem lower_dimensional_analysis_retains_all_four_stages :
    infinityRoute.dependsOn = [.lowerDimensionalUDuality] ∧
      sevenTypeIIRoute.dependsOn = [.moduliInfinityReduction] ∧
      partiallySaturatedRoute.dependsOn = [.sevenDimensionalTypeII] ∧
      generalTypeIIRoute.dependsOn =
        [.moduliInfinityReduction, .sevenDimensionalTypeII,
          .partiallySaturatedStates] := by
  native_decide

theorem five_dimensional_scaling_state_match_and_resolution_are_distinct :
    fiveStateRoute.dependsOn = [.heteroticFiveScaling] ∧
      fiveResolutionRoute.dependsOn =
        [.heteroticFiveScaling, .heteroticFiveStateMatching] ∧
      ¬fiveScalingRoute.dependsOn.contains .heteroticFiveStateMatching := by
  native_decide

theorem seven_dimensional_proposal_is_independent_before_ordered_derivation :
    sevenProposalRoute.dependsOn = [] ∧
      sevenLimitRoute.dependsOn =
        [.sixDimensionalStringDuality, .strongCouplingRadius,
          .heteroticSevenProposal] := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .rrTowerResult .deriveRRChargeResult ∧
      argument.ClaimReliesOnStep
        .rrTowerFormulaPackage .deriveRRTowerResult ∧
      argument.ClaimReliesOnStep .spectrumResult .deriveRRTowerResult ∧
      argument.ClaimReliesOnStep
        .kaluzaKleinResult .deriveSpectrumResult ∧
      argument.ClaimReliesOnStep
        .lowerUDualityResult .deriveRadiusResult ∧
      argument.ClaimReliesOnStep
        .infinityResult .deriveLowerUDualityResult ∧
      argument.ClaimReliesOnStep
        .sevenTypeIIResult .deriveInfinityResult ∧
      argument.ClaimReliesOnStep
        .partiallySaturatedResult .deriveSevenTypeIIResult ∧
      argument.ClaimReliesOnStep
        .generalTypeIIResult .derivePartiallySaturatedResult ∧
      argument.ClaimReliesOnStep
        .fiveScalingResult .deriveHeteroticPuzzleResult ∧
      argument.ClaimReliesOnStep
        .fiveScalingResult .deriveSixDualityResult ∧
      argument.ClaimReliesOnStep
        .fiveStateResult .deriveFiveScalingResult ∧
      argument.ClaimReliesOnStep
        .fiveResolutionResult .deriveFiveStateResult ∧
      argument.ClaimReliesOnStep
        .sevenLimitResult .deriveSevenProposalResult := by
  native_decide

theorem complete_result_relies_on_every_substantive_route :
    argument.ClaimReliesOnStep .completeResult .deriveIIBResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveRRChargeResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveRRTowerResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveSpectrumResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveKaluzaKleinResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveRadiusResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveLowerUDualityResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveInfinityResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveSevenTypeIIResult ∧
      argument.ClaimReliesOnStep
        .completeResult .derivePartiallySaturatedResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveGeneralTypeIIResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveHeteroticPuzzleResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveSixDualityResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveFiveScalingResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveFiveStateResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFiveResolutionResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveFourSDualityResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveGaugeResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveSevenProposalResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveSevenLimitResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveTypeIResult ∧
      argument.ClaimReliesOnStep .completeResult .recordScopeAssessment := by
  native_decide

theorem duality_results_retain_conjectural_status :
    argument.ClaimReliesOnJustification .iibResult .conjecture ∧
      argument.ClaimReliesOnJustification .sixDualityResult .conjecture ∧
      argument.ClaimReliesOnJustification .fiveResolutionResult .conjecture ∧
      argument.ClaimReliesOnJustification .fourSDualityResult .conjecture ∧
      argument.ClaimReliesOnJustification .typeIResult .conjecture := by
  native_decide

theorem rr_results_retain_seed_and_completion_expectations :
    argument.ClaimReliesOnJustification
        .rrChargeResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .rrTowerResult .authorExpectation := by
  native_decide

theorem lower_type_ii_result_retains_dynamical_assumption :
    argument.ClaimReliesOnJustification
      .generalTypeIIResult .authorExpectation := by
  native_decide

theorem seven_dimensional_limit_retains_scaled_k3_assumption :
    argument.ClaimReliesOnJustification
      .sevenLimitResult .authorExpectation := by
  native_decide

theorem complete_result_retains_open_mechanisms_and_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  native_decide

end PhysicsLogic.Papers.WittenStringDynamics1995
