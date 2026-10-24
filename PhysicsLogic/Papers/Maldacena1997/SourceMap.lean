import PhysicsLogic.Logic.Route

/-!
# Maldacena's 1997 D3-Brane Argument

This auxiliary module records source provenance and paper order for the
semantic formalization in `PhysicsLogic.Papers.Maldacena1997`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Maldacena1997

open PhysicsLogic.Logic

inductive Atom where
  | typeIIBContainsNParallelD3Branes
  | alphaPrimeTendsToZeroWithUFixed
  | fixedStretchedStringMassAndHiggsScale
  | superconformalHiggsScaleVanishes
  | d3BranesCoincideAtSuperconformalPoint
  | fullD3MetricEquationTwoTwo
  | d3HarmonicFunctionLosesConstantTerm
  | worldvolumeLimitIsN4UNSuperYangMills
  | worldvolumeAndBulkFormLowEnergyDecomposition
  | worldvolumeTheoryDecouplesFromAsymptoticBulk
  | nearHorizonLimitIsAdS5TimesS5
  | nearHorizonAndBulkFormLowEnergyDecomposition
  | adsRadiusIsFixedByFourPiGN
  | largeNCurvatureControlConditionHolds
  | supergravityReliableInCurvatureControlledRegime
  | worldvolumeTheoryIsUnitary
  | properEnergyInStringUnitsIsAlphaPrimeIndependent
  | finiteProperExcitationsRemainInLimit
  | positiveNearExtremalEnergyDensityIsFixed
  | nearExtremalHorizonScaleObeysMetricRelation
  | nearExtremalHorizonScaleIsFixedInLimit
  | nearExtremalHorizonScaleRemainsFinite
  | nearExtremalHawkingTemperatureIsFinite
  | hawkingFluxPropagatesIntoAdSRegion
  | supergravitySectorIncludedInSYMHilbertSpace
  | admissibleAdSBoundaryConditionIsRequired
  | boundaryConditionIsLeftUnspecified
  | fullTypeIIBWithBoundaryIsDualToSYM
  | superconformalSymmetriesMatch
  | complexCouplingsCorrespond
  | gaugePerturbationTheoryIsUnreliableAtStrongCoupling
  | supergravityCalculationsAreReliableAtStrongCoupling
  | localProcessProperEnergyIsInSupergravityWindow
  | exactObservableDictionaryIsSupplied
  | bulkCalculationDeterminesGaugeObservable
  | bulkQuantumEffectsAreOneOverNCorrections
  | SYMProvidesNonperturbativeDefinitionOfBulkTheory
deriving DecidableEq, Repr

inductive ClaimId where
  | d3Setup
  | decouplingLimit
  | fixedHiggsScale
  | superconformalPoint
  | coincidentBranes
  | fullD3Metric
  | nearHorizonHarmonicLimit
  | worldvolumeDescription
  | worldvolumeBulkDecomposition
  | worldvolumeDecoupling
  | nearHorizonDescription
  | nearHorizonBulkDecomposition
  | radiusScaling
  | strongCouplingRegime
  | supergravityValidity
  | worldvolumeUnitarity
  | properEnergyScaling
  | finiteExcitations
  | nearExtremalEnergyDensity
  | nearExtremalHorizonRelation
  | fixedNearExtremalHorizon
  | finiteNearExtremalHorizon
  | finiteHawkingTemperature
  | hawkingFlux
  | supergravitySector
  | boundaryRequirement
  | boundaryOpenProblem
  | fullDualityConjecture
  | symmetryEvidence
  | couplingEvidence
  | gaugeStrongCouplingFailure
  | bulkStrongCouplingValidity
  | localSupergravityEnergyWindow
  | conditionalObservableTransfer
  | quantumEffectInterpretation
  | nonperturbativeDefinitionProposal
deriving DecidableEq, Repr

inductive StepId where
  | specifyD3Setup
  | takeDecouplingLimit
  | interpretFixedUAsHiggsScale
  | selectSuperconformalPoint
  | deriveCoincidentBranes
  | stateFullD3MetricEquation
  | dropHarmonicConstantTerm
  | identifyWorldvolumeTheory
  | decomposeOpenStringLowEnergyTheory
  | decoupleWorldvolumeFromBulk
  | takeNearHorizonLimit
  | decomposeClosedStringLowEnergyTheory
  | deriveRadiusScaling
  | enterStrongCouplingRegime
  | establishSupergravityRegime
  | useWorldvolumeUnitarity
  | computeProperEnergyScaling
  | retainFiniteProperExcitations
  | fixNearExtremalEnergyDensity
  | deriveNearExtremalHorizonRelation
  | retainFixedNearExtremalHorizon
  | retainFiniteNearExtremalHorizon
  | inferFiniteHawkingTemperature
  | inferHawkingFlux
  | concludeSupergravitySector
  | requireBoundaryCondition
  | leaveBoundaryConditionOpen
  | formulateFullDualityConjecture
  | matchSuperconformalSymmetries
  | matchComplexCouplings
  | delimitGaugePerturbationTheory
  | validateBulkCalculationRegime
  | delimitLocalSupergravityProcess
  | transferBulkCalculation
  | interpretQuantumEffects
  | proposeNonperturbativeDefinition
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "J. Maldacena, The Large N Limit of Superconformal Field Theories and Supergravity, arXiv:hep-th/9711200v1 (1997)"
    locator := locator
    relation := relation }

def abstractSource (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("abstract, p. 1, " ++ locator) relation

def section1 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§1, pp. 1-2, " ++ locator) relation

def section2 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§2, pp. 2-8, " ++ locator) relation

def discussion (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§6, pp. 18-19, " ++ locator) relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .d3Setup
      formula := .atom .typeIIBContainsNParallelD3Branes
      role := .setupPremise
      sources :=
        [section2 "type-IIB theory with N parallel D3 branes"
         .directStatement,
         section2 "self-dual five-form flux on S5 is quantized by the D3 charge"
          .reconstructedStep] },
    { id := .decouplingLimit
      formula := .atom .alphaPrimeTendsToZeroWithUFixed
      role := .setupPremise
      sources :=
        [section2 "decoupling limit alpha' -> 0 with U=r/alpha' fixed, eq. (2.1)"
          .directStatement] },
    { id := .fixedHiggsScale
      formula := .atom .fixedStretchedStringMassAndHiggsScale
      role := .intermediate
      sources :=
        [section2
          "fixed U keeps stretched-string masses and the corresponding Higgs expectation values fixed"
          .directStatement] },
    { id := .superconformalPoint
      formula := .atom .superconformalHiggsScaleVanishes
      role := .setupPremise
      sources :=
        [section2
          "the subsequent analysis specializes to the superconformal point r=0"
          .directStatement] },
    { id := .coincidentBranes
      formula := .atom .d3BranesCoincideAtSuperconformalPoint
      role := .intermediate
      sources :=
        [section2
          "at the superconformal point the separated-brane Higgs scale vanishes"
          .reconstructedStep] },
    { id := .fullD3Metric
      formula := .atom .fullD3MetricEquationTwoTwo
      role := .setupPremise
      sources :=
        [section2
          "full extremal D3 metric ds^2=f^-1/2 dx_parallel^2+f^1/2(dr^2+r^2 dOmega_5^2), with f=1+4 pi g N alpha'^2/r^4, eq. (2.2)"
          .directStatement] },
    { id := .nearHorizonHarmonicLimit
      formula := .atom .d3HarmonicFunctionLosesConstantTerm
      role := .intermediate
      sources :=
        [section2 "full D3 harmonic function f=1+4 pi g N alpha'^2/r^4, eq. (2.2)"
          .directStatement,
         section2 "at fixed U=r/alpha', neglect the constant 1 before eq. (2.3)"
          .directStatement] },
    { id := .worldvolumeDescription
      formula := .atom .worldvolumeLimitIsN4UNSuperYangMills
      role := .intermediate
      sources :=
        [section2 "resulting brane theory is four-dimensional N=4 U(N) SYM"
          .directStatement,
         section2 "the paper selects r=0 as the superconformal point"
          .directStatement,
         section2 "SO(6) R-symmetry rotates the six scalar fields"
          .directStatement] },
    { id := .worldvolumeBulkDecomposition
      formula := .atom .worldvolumeAndBulkFormLowEnergyDecomposition
      role := .intermediate
      sources :=
        [section2
          "the D3 low-energy limit separates worldvolume fields from asymptotic closed strings"
          .directStatement] },
    { id := .worldvolumeDecoupling
      formula := .atom .worldvolumeTheoryDecouplesFromAsymptoticBulk
      role := .intermediate
      sources :=
        [section2 "low-energy D3 theory decouples from the bulk"
          .directStatement] },
    { id := .nearHorizonDescription
      formula := .atom .nearHorizonLimitIsAdS5TimesS5
      role := .intermediate
      sources :=
        [section2 "near-horizon metric is AdS_5 x S^5, eqs. (2.2)-(2.3)"
          .reconstructedStep] },
    { id := .nearHorizonBulkDecomposition
      formula := .atom .nearHorizonAndBulkFormLowEnergyDecomposition
      role := .intermediate
      sources :=
        [section2
          "the same low-energy D3 system separates into the redshifted throat and asymptotic bulk regions"
          .reconstructedStep] },
    { id := .radiusScaling
      formula := .atom .adsRadiusIsFixedByFourPiGN
      role := .intermediate
      sources :=
        [section2 "R^4/alpha'^2 = 4 pi g N from eq. (2.3)"
          .directStatement] },
    { id := .strongCouplingRegime
      formula := .atom .largeNCurvatureControlConditionHolds
      role := .setupPremise
      sources :=
        [section2
          "eq. (2.4) uses gN >> 1 for g <= 1; its footnote replaces this by N/g >> 1 for g > 1"
          .directStatement] },
    { id := .supergravityValidity
      formula := .atom .supergravityReliableInCurvatureControlledRegime
      role := .intermediate
      sources :=
        [section2
          "small curvature makes supergravity reliable in the direct or S-dual large-N frame"
          .directStatement] },
    { id := .worldvolumeUnitarity
      formula := .atom .worldvolumeTheoryIsUnitary
      role := .setupPremise
      sources :=
        [section2 "unitarity of the decoupled worldvolume field theory"
          .directStatement] },
    { id := .properEnergyScaling
      formula := .atom .properEnergyInStringUnitsIsAlphaPrimeIndependent
      role := .intermediate
      sources :=
        [section2 "sqrt(alpha') E_proper = omega (4 pi g N)^(1/4)/U after eq. (2.5)"
          .directStatement] },
    { id := .finiteExcitations
      formula := .atom .finiteProperExcitationsRemainInLimit
      role := .intermediate
      sources :=
        [section2 "finite gauge energy gives finite proper wavelength in alpha' units"
          .reconstructedStep] },
    { id := .nearExtremalEnergyDensity
      formula := .atom .positiveNearExtremalEnergyDensityIsFixed
      role := .setupPremise
      sources :=
        [section2
          "keep the energy density on the brane worldvolume theory (mu) fixed"
          .directStatement] },
    { id := .nearExtremalHorizonRelation
      formula := .atom .nearExtremalHorizonScaleObeysMetricRelation
      role := .intermediate
      sources :=
        [section2 "U_0^4 = (2^7/3) pi^4 g^2 mu in eq. (2.5)"
          .directStatement] },
    { id := .fixedNearExtremalHorizon
      formula := .atom .nearExtremalHorizonScaleIsFixedInLimit
      role := .intermediate
      sources :=
        [section2 "U_0 remains finite as alpha' -> 0"
          .directStatement] },
    { id := .finiteNearExtremalHorizon
      formula := .atom .nearExtremalHorizonScaleRemainsFinite
      role := .intermediate
      sources :=
        [section2 "U_0 remains finite as alpha' -> 0"
          .directStatement] },
    { id := .finiteHawkingTemperature
      formula := .atom .nearExtremalHawkingTemperatureIsFinite
      role := .intermediate
      sources :=
        [section2 "the Hawking temperature is finite"
          .directStatement] },
    { id := .hawkingFlux
      formula := .atom .hawkingFluxPropagatesIntoAdSRegion
      role := .intermediate
      sources :=
        [section2 "finite Hawking temperature gives energy flux into AdS"
          .reconstructedStep] },
    { id := .supergravitySector
      formula := .atom .supergravitySectorIncludedInSYMHilbertSpace
      role := .intermediate
      sources :=
        [abstractSource "large-N CFT Hilbert space includes a supergravity sector"
          .directStatement,
         section2 "large-N SYM includes type-IIB supergravity states and gravitons"
          .directStatement] },
    { id := .boundaryRequirement
      formula := .atom .admissibleAdSBoundaryConditionIsRequired
      role := .setupPremise
      sources :=
        [section1 "AdS theory requires boundary conditions at infinity"
          .directStatement] },
    { id := .boundaryOpenProblem
      formula := .atom .boundaryConditionIsLeftUnspecified
      role := .intermediate
      sources :=
        [section1 "boundary conditions are not specified and are left for the future"
          .directStatement,
         section2 "gauge theory should provide a boundary condition to be determined"
          .directStatement] },
    { id := .fullDualityConjecture
      formula := .atom .fullTypeIIBWithBoundaryIsDualToSYM
      role := .mainConclusion
      sources :=
        [abstractSource "compactified M/string theory is conjectured dual to CFT"
          .directStatement,
         section2 "italicized type-IIB on AdS_5 x S^5 duality conjecture"
          .directStatement] },
    { id := .symmetryEvidence
      formula := .atom .superconformalSymmetriesMatch
      role := .evidence
      sources :=
        [section2
          "SO(2,4) conformal symmetry, SO(6) R-symmetry, and doubled superconformal supersymmetry"
          .directStatement] },
    { id := .couplingEvidence
      formula := .atom .complexCouplingsCorrespond
      role := .evidence
      sources :=
        [section2
          "1/g_YM^2 + i theta/(8 pi^2) = (1/(2 pi))(1/g + i chi/(2 pi))"
          .directStatement] },
    { id := .gaugeStrongCouplingFailure
      formula := .atom .gaugePerturbationTheoryIsUnreliableAtStrongCoupling
      role := .setupPremise
      sources :=
        [section2 "Yang-Mills perturbation theory is unreliable when gN is large"
          .directStatement] },
    { id := .bulkStrongCouplingValidity
      formula := .atom .supergravityCalculationsAreReliableAtStrongCoupling
      role := .setupPremise
      sources :=
        [section2 "supergravity calculations are reliable in the same regime"
          .directStatement] },
    { id := .localSupergravityEnergyWindow
      formula := .atom .localProcessProperEnergyIsInSupergravityWindow
      role := .setupPremise
      sources :=
        [section1
          "local properties and processes require proper energies much bigger than the cosmological-constant scale and smaller than the Planck scale"
          .directStatement] },
    { id := .conditionalObservableTransfer
      formula :=
        .impl
          (Formula.conjunct
            [ .atom .fullTypeIIBWithBoundaryIsDualToSYM,
              .atom .gaugePerturbationTheoryIsUnreliableAtStrongCoupling,
              .atom .supergravityCalculationsAreReliableAtStrongCoupling,
              .atom .localProcessProperEnergyIsInSupergravityWindow,
              .atom .exactObservableDictionaryIsSupplied ])
          (.atom .bulkCalculationDeterminesGaugeObservable)
      role := .intermediate
      sources :=
        [section2 "strong-weak use of supergravity to answer large-N SYM questions"
          .normalizedStatement] },
    { id := .quantumEffectInterpretation
      formula :=
        .impl
          (.atom .fullTypeIIBWithBoundaryIsDualToSYM)
          (.atom .bulkQuantumEffectsAreOneOverNCorrections)
      role := .interpretation
      sources :=
        [section2 "bulk quantum effects interpreted as 1/N effects"
          .directStatement] },
    { id := .nonperturbativeDefinitionProposal
      formula :=
        .impl
          (.atom .fullTypeIIBWithBoundaryIsDualToSYM)
          (.atom .SYMProvidesNonperturbativeDefinitionOfBulkTheory)
      role := .interpretation
      sources :=
        [discussion "duality proposed as a nonperturbative definition of M/string theory"
          .directStatement] } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .specifyD3Setup
      premises := []
      conclusion := .d3Setup
      inference := .introduce
      justification := .definition
      sources := [section2 "opening D3-brane setup" .directStatement] },
    { id := .takeDecouplingLimit
      premises := []
      conclusion := .decouplingLimit
      inference := .reduction
      justification := .controlledApproximation
      sources := [section2 "eq. (2.1)" .directStatement] },
    { id := .interpretFixedUAsHiggsScale
      premises := [.decouplingLimit]
      conclusion := .fixedHiggsScale
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2
          "interpret fixed U as fixed stretched-string mass and Higgs expectation value"
          .directStatement] },
    { id := .selectSuperconformalPoint
      premises := []
      conclusion := .superconformalPoint
      inference := .introduce
      justification := .definition
      sources :=
        [section2
          "independently select r=0 after stating the general fixed-Higgs-scale limit"
          .directStatement] },
    { id := .deriveCoincidentBranes
      premises := [.decouplingLimit, .superconformalPoint]
      conclusion := .coincidentBranes
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2
          "combine the scaled separation with the vanishing conformal-point Higgs scale"
          .reconstructedStep] },
    { id := .stateFullD3MetricEquation
      premises := []
      conclusion := .fullD3Metric
      inference := .introduce
      justification := .deferredCalculation
      sources :=
        [section2 "full D3 solution metric and harmonic function, eq. (2.2)"
          .directStatement] },
    { id := .dropHarmonicConstantTerm
      premises := [.decouplingLimit, .fullD3Metric]
      conclusion := .nearHorizonHarmonicLimit
      inference := .computation
      justification := .paperDerivation
      sources :=
        [section2 "substitute r=alpha' U in eq. (2.2) and neglect the constant 1"
          .directStatement] },
    { id := .identifyWorldvolumeTheory
      premises :=
        [.d3Setup, .decouplingLimit, .fixedHiggsScale,
          .superconformalPoint, .coincidentBranes]
      conclusion := .worldvolumeDescription
      inference := .reduction
      justification := .paperDerivation
      sources :=
        [section2
          "worldvolume limit gives four-dimensional N=4 U(N) SYM at r=0 with six scalar fields"
          .directStatement] },
    { id := .decomposeOpenStringLowEnergyTheory
      premises := [.d3Setup, .decouplingLimit]
      conclusion := .worldvolumeBulkDecomposition
      inference := .reduction
      justification := .physicalPrinciple
      sources :=
        [section2
          "low-energy open-string description splits into worldvolume theory and asymptotic bulk"
          .directStatement] },
    { id := .decoupleWorldvolumeFromBulk
      premises := [.worldvolumeBulkDecomposition]
      conclusion := .worldvolumeDecoupling
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2 "worldvolume and asymptotic bulk sectors decouple"
          .directStatement] },
    { id := .takeNearHorizonLimit
      premises := [.d3Setup, .decouplingLimit, .nearHorizonHarmonicLimit]
      conclusion := .nearHorizonDescription
      inference := .reduction
      justification := .deferredCalculation
      sources := [section2 "eqs. (2.2)-(2.3)" .reconstructedStep] },
    { id := .decomposeClosedStringLowEnergyTheory
      premises := [.d3Setup, .decouplingLimit, .nearHorizonDescription]
      conclusion := .nearHorizonBulkDecomposition
      inference := .reduction
      justification := .physicalPrinciple
      sources :=
        [section2
          "redshift leaves a near-horizon sector isolated from the asymptotic closed-string region"
          .reconstructedStep] },
    { id := .deriveRadiusScaling
      premises := [.d3Setup, .nearHorizonDescription]
      conclusion := .radiusScaling
      inference := .computation
      justification := .deferredCalculation
      sources := [section2 "radius read from eq. (2.3)" .directStatement] },
    { id := .enterStrongCouplingRegime
      premises := []
      conclusion := .strongCouplingRegime
      inference := .approximation
      justification := .controlledApproximation
      sources :=
        [section2
          "direct-frame gN >> 1 condition and S-dual N/g >> 1 footnote after eq. (2.4)"
          .directStatement] },
    { id := .establishSupergravityRegime
      premises := [.radiusScaling, .strongCouplingRegime]
      conclusion := .supergravityValidity
      inference := .approximation
      justification := .controlledApproximation
      sources :=
        [section2
          "curvature reliability in the appropriate direct or S-dual frame"
          .directStatement] },
    { id := .useWorldvolumeUnitarity
      premises := [.worldvolumeDescription]
      conclusion := .worldvolumeUnitarity
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section2 "unitarity used in the finite-temperature argument"
          .directStatement] },
    { id := .computeProperEnergyScaling
      premises :=
        [.d3Setup, .decouplingLimit, .nearHorizonDescription,
         .radiusScaling]
      conclusion := .properEnergyScaling
      inference := .computation
      justification := .paperDerivation
      sources :=
        [section2 "proper-energy redshift formula after eq. (2.5)"
          .directStatement] },
    { id := .retainFiniteProperExcitations
      premises := [.properEnergyScaling]
      conclusion := .finiteExcitations
      inference := .reduction
      justification := .paperDerivation
      sources :=
        [section2 "proper-energy scaling after eq. (2.5)"
          .reconstructedStep] },
    { id := .fixNearExtremalEnergyDensity
      premises := []
      conclusion := .nearExtremalEnergyDensity
      inference := .introduce
      justification := .definition
      sources :=
        [section2 "keep the brane worldvolume energy density mu fixed"
          .directStatement] },
    { id := .deriveNearExtremalHorizonRelation
      premises :=
        [.d3Setup, .decouplingLimit, .nearHorizonDescription,
          .nearExtremalEnergyDensity]
      conclusion := .nearExtremalHorizonRelation
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section2 "near-extremal metric relation in eq. (2.5)"
          .directStatement] },
    { id := .retainFixedNearExtremalHorizon
      premises := []
      conclusion := .fixedNearExtremalHorizon
      inference := .introduce
      justification := .importedResult
      sources :=
        [section2 "U_0 remains finite in the alpha' -> 0 limit"
          .directStatement] },
    { id := .retainFiniteNearExtremalHorizon
      premises :=
        [.d3Setup, .nearExtremalEnergyDensity,
          .nearExtremalHorizonRelation, .fixedNearExtremalHorizon]
      conclusion := .finiteNearExtremalHorizon
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2 "U_0 remains finite in the alpha' -> 0 limit"
          .directStatement] },
    { id := .inferFiniteHawkingTemperature
      premises := [.nearHorizonDescription, .finiteNearExtremalHorizon]
      conclusion := .finiteHawkingTemperature
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section2 "the Hawking temperature is finite"
          .directStatement] },
    { id := .inferHawkingFlux
      premises :=
        [.finiteExcitations, .nearHorizonDescription,
          .finiteHawkingTemperature]
      conclusion := .hawkingFlux
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section2 "finite Hawking temperature and flux into AdS"
          .directStatement] },
    { id := .concludeSupergravitySector
      premises :=
        [.worldvolumeDescription, .worldvolumeBulkDecomposition,
         .nearHorizonDescription, .nearHorizonBulkDecomposition,
         .supergravityValidity, .worldvolumeUnitarity, .finiteExcitations,
         .hawkingFlux]
      conclusion := .supergravitySector
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2 "conclusion that the SYM Hilbert space includes supergravity states"
          .directStatement] },
    { id := .requireBoundaryCondition
      premises := [.nearHorizonDescription]
      conclusion := .boundaryRequirement
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section1 "global AdS boundary-condition requirement"
          .directStatement] },
    { id := .leaveBoundaryConditionOpen
      premises := [.boundaryRequirement]
      conclusion := .boundaryOpenProblem
      inference := .obstruction
      justification := .openObligation
      sources :=
        [section1 "boundary condition left for future work"
          .directStatement] },
    { id := .formulateFullDualityConjecture
      premises := []
      conclusion := .fullDualityConjecture
      inference := .logicalComposition
      justification := .conjecture
      sources :=
        [section2 "from gravity sector to the explicitly labeled conjecture"
          .directStatement] },
    { id := .matchSuperconformalSymmetries
      premises := [.nearHorizonDescription, .worldvolumeDescription]
      conclusion := .symmetryEvidence
      inference := .evidentialSupport
      justification := .paperDerivation
      sources :=
        [section2
          "match the explicit D3 superconformal symmetry data"
          .directStatement] },
    { id := .matchComplexCouplings
      premises := [.nearHorizonDescription, .worldvolumeDescription]
      conclusion := .couplingEvidence
      inference := .evidentialSupport
      justification := .paperDerivation
      sources :=
        [section2
          "match real and imaginary parts of the displayed complex coupling"
          .directStatement] },
    { id := .delimitGaugePerturbationTheory
      premises :=
        [.worldvolumeDescription, .strongCouplingRegime,
         .supergravityValidity]
      conclusion := .gaugeStrongCouplingFailure
      inference := .approximation
      justification := .controlledApproximation
      sources :=
        [section2 "gauge perturbation theory fails in the selected strong-coupling regime"
          .directStatement] },
    { id := .validateBulkCalculationRegime
      premises := [.supergravityValidity]
      conclusion := .bulkStrongCouplingValidity
      inference := .approximation
      justification := .controlledApproximation
      sources :=
        [section2 "supergravity is reliable in the curvature-controlled large-N frame"
          .directStatement] },
    { id := .delimitLocalSupergravityProcess
      premises := []
      conclusion := .localSupergravityEnergyWindow
      inference := .approximation
      justification := .controlledApproximation
      sources :=
        [section1
          "local processes are isolated only in the proper-energy window between the cosmological-constant and Planck scales"
          .directStatement] },
    { id := .transferBulkCalculation
      premises := []
      conclusion := .conditionalObservableTransfer
      inference := .transport
      justification := .logicalRule
      sources :=
        [section2 "conditional strong/weak calculational use"
          .normalizedStatement] },
    { id := .interpretQuantumEffects
      premises := []
      conclusion := .quantumEffectInterpretation
      inference := .interpretation
      justification := .interpretiveInference
      sources :=
        [section2 "1/N interpretation of bulk quantum effects"
          .directStatement] },
    { id := .proposeNonperturbativeDefinition
      premises := []
      conclusion := .nonperturbativeDefinitionProposal
      inference := .interpretation
      justification := .interpretiveInference
      sources :=
        [discussion "nonperturbative-definition proposal"
          .directStatement] } ]

inductive RouteId where
  | d3Decoupling
  | exactDuality
  | strongWeakCalculation
  | interpretation
deriving DecidableEq, Repr

inductive RouteKind where
  | controlledSectorDerivation
  | conjecturalExtension
  | conditionalCalculation
  | paradigmInterpretation
deriving DecidableEq, Repr

def d3DecouplingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .d3Decoupling
    kind := .controlledSectorDerivation
    dependsOn := []
    steps :=
      [.specifyD3Setup, .takeDecouplingLimit,
       .interpretFixedUAsHiggsScale, .selectSuperconformalPoint,
       .deriveCoincidentBranes,
       .stateFullD3MetricEquation,
       .dropHarmonicConstantTerm,
       .identifyWorldvolumeTheory, .decomposeOpenStringLowEnergyTheory,
       .decoupleWorldvolumeFromBulk, .takeNearHorizonLimit,
       .decomposeClosedStringLowEnergyTheory, .deriveRadiusScaling,
       .enterStrongCouplingRegime,
       .establishSupergravityRegime, .useWorldvolumeUnitarity,
       .computeProperEnergyScaling, .retainFiniteProperExcitations,
       .fixNearExtremalEnergyDensity,
       .deriveNearExtremalHorizonRelation,
       .retainFixedNearExtremalHorizon,
       .retainFiniteNearExtremalHorizon,
       .inferFiniteHawkingTemperature,
       .inferHawkingFlux,
       .concludeSupergravitySector]
    outputs :=
      [.decouplingLimit, .fixedHiggsScale, .superconformalPoint,
       .coincidentBranes, .fullD3Metric, .nearHorizonHarmonicLimit,
       .worldvolumeDescription, .worldvolumeBulkDecomposition,
       .worldvolumeDecoupling, .nearHorizonDescription,
       .nearHorizonBulkDecomposition,
       .radiusScaling, .strongCouplingRegime,
       .supergravityValidity, .properEnergyScaling,
       .finiteExcitations, .nearExtremalEnergyDensity,
       .nearExtremalHorizonRelation, .fixedNearExtremalHorizon,
       .finiteNearExtremalHorizon,
       .finiteHawkingTemperature, .supergravitySector] }

def exactDualityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactDuality
    kind := .conjecturalExtension
    dependsOn := [.d3Decoupling]
    steps :=
      [.requireBoundaryCondition, .leaveBoundaryConditionOpen,
       .formulateFullDualityConjecture,
       .matchSuperconformalSymmetries, .matchComplexCouplings]
    outputs :=
      [.boundaryRequirement, .boundaryOpenProblem,
       .fullDualityConjecture, .symmetryEvidence, .couplingEvidence] }

def strongWeakCalculationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .strongWeakCalculation
    kind := .conditionalCalculation
    dependsOn := [.d3Decoupling]
    steps :=
      [.delimitGaugePerturbationTheory,
       .validateBulkCalculationRegime,
       .delimitLocalSupergravityProcess,
       .transferBulkCalculation]
    outputs :=
      [.gaugeStrongCouplingFailure, .bulkStrongCouplingValidity,
        .localSupergravityEnergyWindow, .conditionalObservableTransfer] }

def interpretationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interpretation
    kind := .paradigmInterpretation
    dependsOn := []
    steps :=
      [.interpretQuantumEffects, .proposeNonperturbativeDefinition]
    outputs :=
      [.quantumEffectInterpretation,
       .nonperturbativeDefinitionProposal] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [d3DecouplingRoute, exactDualityRoute,
   strongWeakCalculationRoute, interpretationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Maldacena 1997: D3-Brane Decoupling and the AdS/CFT Conjecture"
    sources :=
      [originalPaper "arXiv v1, submitted November 27, 1997"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .fullDualityConjecture }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    d3DecouplingRoute.dependsOn = [] ∧
      exactDualityRoute.dependsOn = [.d3Decoupling] ∧
      strongWeakCalculationRoute.dependsOn = [.d3Decoupling] ∧
      interpretationRoute.dependsOn = [] := by
  native_decide

def dependent_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .requireBoundaryCondition =
      some ([.nearHorizonDescription], .boundaryRequirement) ∧
    argument.stepRule? .matchSuperconformalSymmetries =
      some ([.nearHorizonDescription, .worldvolumeDescription],
        .symmetryEvidence) ∧
    argument.stepRule? .matchComplexCouplings =
      some ([.nearHorizonDescription, .worldvolumeDescription],
        .couplingEvidence) ∧
    argument.stepRule? .delimitGaugePerturbationTheory =
      some ([.worldvolumeDescription, .strongCouplingRegime,
        .supergravityValidity], .gaugeStrongCouplingFailure) ∧
    argument.stepRule? .validateBulkCalculationRegime =
      some ([.supergravityValidity], .bulkStrongCouplingValidity)

theorem dependent_steps_name_inherited_outputs :
    dependent_step_rules_name_inherited_outputs := by
  unfold dependent_step_rules_name_inherited_outputs
  native_decide

/--
The later calculational and interpretive claims are implication-valued in the
claim table, so their steps do not consume an accepted duality certificate.
They do not turn the paper's conjecture into an established predecessor merely
because they are written after it.
-/
theorem conditional_routes_do_not_claim_accepted_duality :
    strongWeakCalculationRoute.outputs =
        [.gaugeStrongCouplingFailure, .bulkStrongCouplingValidity,
          .localSupergravityEnergyWindow, .conditionalObservableTransfer] ∧
      interpretationRoute.outputs =
        [.quantumEffectInterpretation,
          .nonperturbativeDefinitionProposal] ∧
      argument.stepRule? .transferBulkCalculation =
        some ([], .conditionalObservableTransfer) ∧
      argument.stepRule? .interpretQuantumEffects =
        some ([], .quantumEffectInterpretation) ∧
      argument.stepRule? .proposeNonperturbativeDefinition =
        some ([], .nonperturbativeDefinitionProposal) ∧
      (ClaimId.conditionalObservableTransfer,
          Formula.impl
            (Formula.conjunct
              [ Formula.atom Atom.fullTypeIIBWithBoundaryIsDualToSYM,
                Formula.atom
                  Atom.gaugePerturbationTheoryIsUnreliableAtStrongCoupling,
                Formula.atom
                  Atom.supergravityCalculationsAreReliableAtStrongCoupling,
                Formula.atom
                  Atom.localProcessProperEnergyIsInSupergravityWindow,
                Formula.atom Atom.exactObservableDictionaryIsSupplied ])
            (Formula.atom Atom.bulkCalculationDeterminesGaugeObservable)) ∈
        (claims.map fun claim => (claim.id, claim.formula)) ∧
      (ClaimId.quantumEffectInterpretation,
          Formula.impl
            (Formula.atom Atom.fullTypeIIBWithBoundaryIsDualToSYM)
            (Formula.atom Atom.bulkQuantumEffectsAreOneOverNCorrections)) ∈
        (claims.map fun claim => (claim.id, claim.formula)) ∧
      (ClaimId.nonperturbativeDefinitionProposal,
          Formula.impl
            (Formula.atom Atom.fullTypeIIBWithBoundaryIsDualToSYM)
            (Formula.atom
              Atom.SYMProvidesNonperturbativeDefinitionOfBulkTheory)) ∈
        (claims.map fun claim => (claim.id, claim.formula)) := by
  native_decide

def dependent_routes_consume_certified_predecessor_outputs_property : Prop :=
  argument.ClaimReliesOnStep
      .boundaryRequirement .takeNearHorizonLimit ∧
    argument.ClaimReliesOnStep
      .symmetryEvidence .takeNearHorizonLimit ∧
    argument.ClaimReliesOnStep
      .symmetryEvidence .identifyWorldvolumeTheory ∧
    argument.ClaimReliesOnStep
      .couplingEvidence .takeNearHorizonLimit ∧
    argument.ClaimReliesOnStep
      .couplingEvidence .identifyWorldvolumeTheory ∧
    argument.ClaimReliesOnStep
      .gaugeStrongCouplingFailure .identifyWorldvolumeTheory ∧
    argument.ClaimReliesOnStep
      .gaugeStrongCouplingFailure .enterStrongCouplingRegime ∧
    argument.ClaimReliesOnStep
      .gaugeStrongCouplingFailure .establishSupergravityRegime ∧
    argument.ClaimReliesOnStep
      .bulkStrongCouplingValidity .establishSupergravityRegime

theorem dependent_routes_consume_certified_predecessor_outputs :
    dependent_routes_consume_certified_predecessor_outputs_property := by
  unfold dependent_routes_consume_certified_predecessor_outputs_property
  native_decide

theorem full_duality_retains_conjecture_status :
    argument.ClaimReliesOnJustification
      .fullDualityConjecture .conjecture := by
  native_decide

theorem full_duality_records_exact_conjecture_origin :
    argument.ClaimReliesOnJustificationOrigin
      .fullDualityConjecture .formulateFullDualityConjecture
        .conjecture := by
  native_decide

theorem symmetry_evidence_is_independent_of_duality_conjecture :
    argument.ClaimIndependentOfJustification
      .symmetryEvidence .conjecture := by
  native_decide

theorem symmetry_evidence_is_independent_of_duality_step :
    argument.ClaimIndependentOfStep
      .symmetryEvidence .formulateFullDualityConjecture := by
  native_decide

theorem boundary_problem_retains_open_obligation_status :
    argument.ClaimReliesOnJustification
      .boundaryOpenProblem .openObligation := by
  native_decide

theorem boundary_open_problem_consumes_required_boundary_and_is_exported :
    exactDualityRoute.outputs.contains .boundaryRequirement = true ∧
      exactDualityRoute.outputs.contains .boundaryOpenProblem = true ∧
        argument.ClaimReliesOnStep
          .boundaryOpenProblem .requireBoundaryCondition ∧
          argument.ClaimReliesOnStep
            .boundaryOpenProblem .leaveBoundaryConditionOpen ∧
            argument.ClaimIndependentOfStep
              .boundaryOpenProblem .formulateFullDualityConjecture := by
  native_decide

theorem local_energy_window_is_not_inferred_from_large_n_reliability :
    argument.ClaimIndependentOfStep
        .localSupergravityEnergyWindow .establishSupergravityRegime ∧
      argument.ClaimReliesOnJustification
        .localSupergravityEnergyWindow .controlledApproximation := by
  native_decide

theorem superconformal_point_is_not_inferred_from_fixed_higgs_scale :
    argument.ClaimIndependentOfStep
        .superconformalPoint .interpretFixedUAsHiggsScale ∧
      argument.ClaimReliesOnJustification
        .superconformalPoint .definition := by
  decide

theorem worldvolume_description_uses_independent_conformal_specialization :
    argument.ClaimReliesOnStep
        .worldvolumeDescription .interpretFixedUAsHiggsScale ∧
      argument.ClaimReliesOnStep
        .worldvolumeDescription .selectSuperconformalPoint ∧
      argument.ClaimReliesOnStep
        .worldvolumeDescription .deriveCoincidentBranes := by
  decide

theorem harmonic_limit_consumes_full_d3_metric_formula :
    argument.stepRule? .dropHarmonicConstantTerm =
        some ([.decouplingLimit, .fullD3Metric],
          .nearHorizonHarmonicLimit) ∧
      argument.ClaimReliesOnStep
        .nearHorizonHarmonicLimit .stateFullD3MetricEquation ∧
      argument.ClaimReliesOnStep
        .nearHorizonDescription .stateFullD3MetricEquation := by
  native_decide

end PhysicsLogic.Papers.Maldacena1997
