import PhysicsLogic.Logic.Route

/-!
# AMPS 2012 Source Map

This auxiliary module records provenance and paper order for the semantic
formalization in `PhysicsLogic.Papers.AMPS2012`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AMPS2012

open PhysicsLogic.Logic

inductive Atom where
  | postulate1UnitarySMatrix
  | postulate2SemiclassicalExterior
  | postulate3FiniteStateCount
  | postulate4NoDrama
  | blackHoleIsOlderThanPageTime
  | selectedModeIsLowPartialWave
  | lowModeIsAccessibleLateRadiation
  | oldUnitaryRadiationHasDecreasingEntropy
  | semiclassicalNoDramaMakesInteriorPairPure
  | pureInteriorPairSeparatesFromEarlyRadiation
  | outgoingModeIsThermal
  | outgoingModeEntropyIsNonnegative
  | strongSubadditivityHolds
  | entropyRouteExcludesCorePostulates
  | typicalHawkingStateAssumption
  | observerKnowsInitialStateAndSMatrix
  | earlyRadiationProjectionRepresentsLateNumber
  | earlyRadiationPredictsLateNumber
  | postulate2EvolvesModeBackward
  | selectedObserverHasNonzeroMass
  | observerFallInIncreasesBlackHoleMassAndEntropy
  | selectedWavepacketSeparatedBeforeObserverMerge
  | stretchedHorizonDynamicsIsCausal
  | observerMergeDoesNotAffectSeparatedMode
  | selectedModeHasNonzeroTransmission
  | outgoingModeHasBogoliubovExpansion
  | bogoliubovTransformationMixesCreationOperators
  | creationMixingNormIsPositive
  | lateNumberStateIsFixed
  | fixedLateNumberStateHasZeroEigenstateDefect
  | infallingVacuumBogoliubovDefectIsCalculated
  | fixedLateNumberStateIsNotInfallingVacuum
  | unperformedEarlyMeasurementStillExcludesInfallingVacuum
  | infallingObserverEncountersHighEnergyQuantum
  | modeRouteExcludesCorePostulates
  | selectedModeIsHighPartialWave
  | highModeIsExtractableByMining
  | miningBackreactionIsControlled
  | miningRecordJoinsLateRadiation
  | miningMakesHighModeAccessible
  | miningExtensionExcludesNoDrama
  | blackHoleIsAfterScramblingBeforePageTime
  | sampledSubsystemIsExpectedToBeIntrinsicallyOld
  | earlyBlackHoleRequiresDramaOrNovelExteriorPhysics
  | contradictionLeavesThreeResolutionBranches
  | rindlerHorizonIsOutsideArgumentScope
  | deSitterApplicationIsLeftOpen
deriving DecidableEq, Repr

inductive ClaimId where
  | postulate1
  | postulate2
  | postulate3
  | postulate4
  | oldBlackHole
  | lowPartialWave
  | naturalLowModeAccess
  | entropyDecrease
  | pureInteriorPair
  | pairSeparation
  | thermalLateMode
  | nonnegativeLateModeEntropy
  | strongSubadditivity
  | entropyIncompatibility
  | typicality
  | observerKnowledge
  | earlyProjection
  | earlyPrediction
  | backwardEvolution
  | physicalObserverMass
  | observerBackreaction
  | separatedWavepacket
  | causalStretchedHorizon
  | observerBackreactionScope
  | modeTransmission
  | bogoliubovExpansion
  | bogoliubovMixing
  | positiveCreationMixingNorm
  | fixedLateNumber
  | zeroEigenstateDefect
  | vacuumBogoliubovDefect
  | nonvacuum
  | measurementIndependence
  | highEnergyEncounter
  | modeIncompatibility
  | highPartialWave
  | miningExtractability
  | miningBackreaction
  | miningRecord
  | miningAccess
  | miningNoDramaFailure
  | afterScrambling
  | intrinsicOldnessExpectation
  | earlyBlackHoleAlternative
  | resolutionTrilemma
  | rindlerExclusion
  | deSitterOpenProblem
deriving DecidableEq, Repr

inductive StepId where
  | statePostulate1
  | statePostulate2
  | statePostulate3
  | statePostulate4
  | selectOldBlackHole
  | selectLowPartialWave
  | identifyNaturalLowMode
  | inferEntropyDecrease
  | inferPureInteriorPair
  | separatePurePairFromEarlyRadiation
  | establishThermalLateMode
  | deriveLateModeEntropyNonnegative
  | invokeStrongSubadditivity
  | deriveEntropyIncompatibility
  | stateTypicalityAssumption
  | stateObserverKnowledge
  | constructEarlyProjection
  | predictLateNumberFromEarlyRadiation
  | evolveModeBackward
  | statePhysicalObserverMass
  | inferObserverBackreaction
  | selectSeparatedWavepacket
  | assumeCausalStretchedHorizon
  | closeObserverBackreactionLoophole
  | establishModeTransmission
  | stateBogoliubovExpansion
  | invokeBogoliubovMixing
  | calculateCreationMixingNorm
  | fixLateNumberState
  | identifyZeroEigenstateDefect
  | calculateVacuumBogoliubovDefect
  | excludeInfallingVacuum
  | establishMeasurementIndependence
  | inferHighEnergyEncounter
  | deriveModeIncompatibility
  | selectHighPartialWave
  | establishMiningExtractability
  | controlMiningBackreaction
  | includeMiningRecord
  | establishMiningAccess
  | extendFailureOfNoDrama
  | movePastScramblingTime
  | expectIntrinsicOldness
  | extendToEarlyBlackHole
  | stateResolutionTrilemma
  | delimitRindlerScope
  | leaveDeSitterOpen
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. Almheiri, D. Marolf, J. Polchinski, and J. Sully, Black Holes: Complementarity or Firewalls?, arXiv:1207.3123v1 (2012)"
    locator := locator
    relation := relation }

def abstractSource (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("abstract, " ++ locator) relation

def section2 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§2, Complementarity is not enough, " ++ locator) relation

def section3 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§3, Further discussion, " ++ locator) relation

def conclusionSource (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§4, Conclusions, " ++ locator) relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .postulate1
      formula := .atom .postulate1UnitarySMatrix
      role := .setupPremise
      sources :=
        [section2 "Postulate 1, standard quantum evolution and a unitary S-matrix from infalling matter to Hawking-like radiation"
          .directStatement] },
    { id := .postulate2
      formula := .atom .postulate2SemiclassicalExterior
      role := .setupPremise
      sources :=
        [section2 "Postulate 2, semiclassical equations outside the stretched horizon"
          .directStatement] },
    { id := .postulate3
      formula := .atom .postulate3FiniteStateCount
      role := .setupPremise
      sources :=
        [section2 "Postulate 3, discrete levels and dim H_M = exp(S(M))"
          .directStatement] },
    { id := .postulate4
      formula := .atom .postulate4NoDrama
      role := .setupPremise
      sources :=
        [section2 "Postulate 4, ordinary free-fall crossing with exponentially suppressed probability for E much greater than 1/r_s quanta"
          .directStatement] },
    { id := .oldBlackHole
      formula := .atom .blackHoleIsOlderThanPageTime
      role := .setupPremise
      sources :=
        [section2 "division after the Page time defines an old black hole"
          .directStatement] },
    { id := .lowPartialWave
      formula := .atom .selectedModeIsLowPartialWave
      role := .setupPremise
      sources :=
        [section2 "unit transmission for a few low partial waves"
          .directStatement] },
    { id := .naturalLowModeAccess
      formula := .atom .lowModeIsAccessibleLateRadiation
      role := .intermediate
      sources :=
        [section2 "localized outgoing Hawking packet with lowering operator b"
          .directStatement] },
    { id := .entropyDecrease
      formula := .atom .oldUnitaryRadiationHasDecreasingEntropy
      role := .intermediate
      sources :=
        [section2 "for an old black hole S_AB < S_A"
          .directStatement] },
    { id := .pureInteriorPair
      formula := .atom .semiclassicalNoDramaMakesInteriorPairPure
      role := .intermediate
      sources :=
        [section2
          "semiclassical exterior mode identification together with absence of infalling drama gives S_BC = 0"
          .directStatement] },
    { id := .pairSeparation
      formula := .atom .pureInteriorPairSeparatesFromEarlyRadiation
      role := .intermediate
      sources :=
        [section2 "from pure BC, S_ABC = S_A" .reconstructedStep] },
    { id := .thermalLateMode
      formula := .atom .outgoingModeIsThermal
      role := .setupPremise
      sources :=
        [section2 "the density matrix for B is thermal"
          .directStatement] },
    { id := .nonnegativeLateModeEntropy
      formula := .atom .outgoingModeEntropyIsNonnegative
      role := .intermediate
      sources :=
        [section2
          "thermal B has nonnegative entropy; strict positivity only strengthens the displayed contradiction"
          .reconstructedStep] },
    { id := .strongSubadditivity
      formula := .atom .strongSubadditivityHolds
      role := .setupPremise
      sources :=
        [section2
          "strong-subadditivity inequality for A = early radiation, B = outgoing mode, and C = interior partner"
          .directStatement] },
    { id := .entropyIncompatibility
      formula := .atom .entropyRouteExcludesCorePostulates
      role := .mainConclusion
      sources :=
        [abstractSource "the three statements cannot all be true"
          .directStatement,
         section2 "postulates 1, 2, and 4 are inconsistent for an old black hole"
          .directStatement] },
    { id := .typicality
      formula := .atom .typicalHawkingStateAssumption
      role := .setupPremise
      sources :=
        [section2 "random-state assumption used by the projection-operator route"
          .directStatement] },
    { id := .observerKnowledge
      formula := .atom .observerKnowsInitialStateAndSMatrix
      role := .setupPremise
      sources :=
        [section2 "observer knows the initial state and black-hole S-matrix"
          .directStatement] },
    { id := .earlyProjection
      formula := .atom .earlyRadiationProjectionRepresentsLateNumber
      role := .intermediate
      sources :=
        [section2
          "operators on early radiation act on the Hawking state as projections onto arbitrary late-radiation subspaces"
          .directStatement,
         originalPaper
           "appendix A, eq. (A.2): the early operator approximately reproduces the late projection on the Hawking state"
           .directStatement] },
    { id := .earlyPrediction
      formula := .atom .earlyRadiationPredictsLateNumber
      role := .intermediate
      sources :=
        [section2 "early-radiation measurements predict the late b-number"
          .directStatement] },
    { id := .backwardEvolution
      formula := .atom .postulate2EvolvesModeBackward
      role := .intermediate
      sources :=
        [section2 "Postulate 2 evolves b backward outside the stretched horizon"
          .directStatement] },
    { id := .physicalObserverMass
      formula := .atom .selectedObserverHasNonzeroMass
      role := .setupPremise
      sources :=
        [section2 "a physical observer has nonzero mass"
          .directStatement] },
    { id := .observerBackreaction
      formula := .atom .observerFallInIncreasesBlackHoleMassAndEntropy
      role := .intermediate
      sources :=
        [section2
          "the observer's fall-in increases the mass and entropy of the black hole"
          .directStatement] },
    { id := .separatedWavepacket
      formula := .atom .selectedWavepacketSeparatedBeforeObserverMerge
      role := .setupPremise
      sources :=
        [section2
          "choose a Hawking wavepacket already separated from the stretched horizon by a finite amount when the infalling observer encounters it"
          .directStatement] },
    { id := .causalStretchedHorizon
      formula := .atom .stretchedHorizonDynamicsIsCausal
      role := .setupPremise
      sources :=
        [section2 "assume that the dynamics of the stretched horizon is causal"
          .directStatement] },
    { id := .observerBackreactionScope
      formula := .atom .observerMergeDoesNotAffectSeparatedMode
      role := .intermediate
      sources :=
        [section2
          "by postulate 2, further evolution of the separated mode is semiclassical and unaffected by the observer's subsequent merging with the black hole"
          .reconstructedStep] },
    { id := .modeTransmission
      formula := .atom .selectedModeHasNonzeroTransmission
      role := .setupPremise
      sources :=
        [section2 "unit-magnitude transmission for the selected low partial waves"
          .directStatement,
         originalPaper
           "appendix B, nonzero T in the gray-body number-operator formula"
           .directStatement] },
    { id := .bogoliubovExpansion
      formula := .atom .outgoingModeHasBogoliubovExpansion
      role := .setupPremise
      sources :=
        [section2 "b=integral d omega (B(omega) a_omega + C(omega) a†_omega), eq. (2.2)"
          .directStatement] },
    { id := .bogoliubovMixing
      formula := .atom .bogoliubovTransformationMixesCreationOperators
      role := .setupPremise
      sources :=
        [section2 "the C(omega) a†_omega term in eq. (2.2) has nonzero support"
          .directStatement] },
    { id := .positiveCreationMixingNorm
      formula := .atom .creationMixingNormIsPositive
      role := .intermediate
      sources :=
        [section2
          "the nonzero C(omega) creation kernel in eq. (2.2), whose squared norm supplies the excitation"
          .reconstructedStep,
         originalPaper
           "appendix B, eq. (B.3): the same integral of C(omega) a†_omega appears in N_b |psi>"
          .directStatement] },
    { id := .fixedLateNumber
      formula := .atom .lateNumberStateIsFixed
      role := .intermediate
      sources :=
        [section2 "projecting early radiation fixes a b†b eigenspace"
          .reconstructedStep] },
    { id := .zeroEigenstateDefect
      formula := .atom .fixedLateNumberStateHasZeroEigenstateDefect
      role := .intermediate
      sources :=
        [section2 "projection onto a b†b eigenspace"
          .reconstructedStep] },
    { id := .vacuumBogoliubovDefect
      formula := .atom .infallingVacuumBogoliubovDefectIsCalculated
      role := .intermediate
      sources :=
        [section2 "creation term in eq. (2.2) acting on the a-vacuum"
         .directStatement,
         originalPaper
           "appendix B, eq. (B.3): N_b |psi> = T(T* d† + R* c†) integral C(omega) a†_omega |psi>, giving order-|T|^2 particle content"
           .directStatement] },
    { id := .nonvacuum
      formula := .atom .fixedLateNumberStateIsNotInfallingVacuum
      role := .intermediate
      sources :=
        [section2 "state cannot be both an a-vacuum and b†b eigenstate"
          .directStatement] },
    { id := .measurementIndependence
      formula :=
        .atom .unperformedEarlyMeasurementStillExcludesInfallingVacuum
      role := .intermediate
      sources :=
        [section2
          "the infaller need not actually make the early-radiation measurement; its possibility is enough"
          .directStatement] },
    { id := .highEnergyEncounter
      formula := .atom .infallingObserverEncountersHighEnergyQuantum
      role := .intermediate
      sources :=
        [section2 "postulates 1 and 2 imply high-energy modes for the infaller"
          .directStatement] },
    { id := .modeIncompatibility
      formula := .atom .modeRouteExcludesCorePostulates
      role := .mainConclusion
      sources :=
        [section2
          "Figure 1 and following paragraph: for the causally separated packet, one of postulates 1, 2, 4 fails"
          .directStatement] },
    { id := .highPartialWave
      formula := .atom .selectedModeIsHighPartialWave
      role := .setupPremise
      sources :=
        [section3 "a separately selected high angular-momentum mode behind the potential barrier"
          .directStatement] },
    { id := .miningExtractability
      formula := .atom .highModeIsExtractableByMining
      role := .setupPremise
      sources :=
        [section3 "mining extracts energy from high angular-momentum modes"
          .directStatement] },
    { id := .miningBackreaction
      formula := .atom .miningBackreactionIsControlled
      role := .setupPremise
      sources :=
        [section3 "appendix mining analysis controls backreaction while limiting rate"
          .directStatement] },
    { id := .miningRecord
      formula := .atom .miningRecordJoinsLateRadiation
      role := .intermediate
      sources :=
        [section3 "internal state of mining equipment counts as late radiation"
          .directStatement] },
    { id := .miningAccess
      formula := .atom .miningMakesHighModeAccessible
      role := .intermediate
      sources :=
        [section3 "section 2 argument applies to mined higher partial waves"
          .directStatement] },
    { id := .miningNoDramaFailure
      formula := .atom .miningExtensionExcludesNoDrama
      role := .mainConclusion
      sources :=
        [section3 "Postulate 4 is violated for mined modes; firewall suggestion"
          .directStatement] },
    { id := .afterScrambling
      formula := .atom .blackHoleIsAfterScramblingBeforePageTime
      role := .setupPremise
      sources :=
        [section2 "a separate extension regime after the scrambling time but before the Page time"
          .directStatement] },
    { id := .intrinsicOldnessExpectation
      formula := .atom .sampledSubsystemIsExpectedToBeIntrinsicallyOld
      role := .intermediate
      sources :=
        [section2 "if sampled degrees are typical, they are old intrinsically"
          .directStatement] },
    { id := .earlyBlackHoleAlternative
      formula := .atom .earlyBlackHoleRequiresDramaOrNovelExteriorPhysics
      role := .mainConclusion
      sources :=
        [section2 "after scrambling, expect drama or novel exterior physics"
          .directStatement] },
    { id := .resolutionTrilemma
      formula := .atom .contradictionLeavesThreeResolutionBranches
      role := .intermediate
      sources :=
        [abstractSource "firewall is conservative, novel dynamics is an alternative"
          .directStatement,
         conclusionSource "firewall or novel macroscopic exterior dynamics"
          .directStatement] },
    { id := .rindlerExclusion
      formula := .atom .rindlerHorizonIsOutsideArgumentScope
      role := .intermediate
      sources :=
        [conclusionSource "Rindler horizons do not evaporate and never become old"
          .directStatement] },
    { id := .deSitterOpenProblem
      formula := .atom .deSitterApplicationIsLeftOpen
      role := .intermediate
      sources :=
        [conclusionSource "de Sitter application left for future work"
          .directStatement] } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .statePostulate1
      premises := []
      conclusion := .postulate1
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "Postulate 1" .directStatement] },
    { id := .statePostulate2
      premises := []
      conclusion := .postulate2
      inference := .introduce
      justification := .controlledApproximation
      sources := [section2 "Postulate 2" .directStatement] },
    { id := .statePostulate3
      premises := []
      conclusion := .postulate3
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "Postulate 3" .directStatement] },
    { id := .statePostulate4
      premises := []
      conclusion := .postulate4
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "Postulate 4" .directStatement] },
    { id := .selectOldBlackHole
      premises := []
      conclusion := .oldBlackHole
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "division after Page time" .directStatement] },
    { id := .selectLowPartialWave
      premises := []
      conclusion := .lowPartialWave
      inference := .approximation
      justification := .controlledApproximation
      sources := [section2 "simplified gray-body factors" .directStatement] },
    { id := .identifyNaturalLowMode
      premises := [.lowPartialWave]
      conclusion := .naturalLowModeAccess
      inference := .transport
      justification := .controlledApproximation
      sources := [section2 "outgoing Hawking packet b" .directStatement] },
    { id := .inferEntropyDecrease
      premises := [.postulate1, .oldBlackHole, .naturalLowModeAccess]
      conclusion := .entropyDecrease
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section2 "S_AB < S_A" .directStatement] },
    { id := .inferPureInteriorPair
      premises := [.postulate2, .postulate4]
      conclusion := .pureInteriorPair
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section2
          "semiclassical exterior mode B and no-drama interior partner C give S_BC = 0"
          .directStatement] },
    { id := .separatePurePairFromEarlyRadiation
      premises := [.pureInteriorPair]
      conclusion := .pairSeparation
      inference := .logicalComposition
      justification := .importedResult
      sources := [section2 "S_ABC = S_A" .reconstructedStep] },
    { id := .establishThermalLateMode
      premises := [.postulate2, .naturalLowModeAccess]
      conclusion := .thermalLateMode
      inference := .approximation
      justification := .controlledApproximation
      sources := [section2 "B is thermal" .directStatement] },
    { id := .deriveLateModeEntropyNonnegative
      premises := [.thermalLateMode]
      conclusion := .nonnegativeLateModeEntropy
      inference := .logicalComposition
      justification := .importedResult
      sources :=
        [section2
          "thermal entropy of B is nonnegative; positivity makes the failure stronger"
          .reconstructedStep] },
    { id := .invokeStrongSubadditivity
      premises := []
      conclusion := .strongSubadditivity
      inference := .introduce
      justification := .importedResult
      sources :=
        [section2
          "strong subadditivity on the distinct early-radiation, outgoing-mode, and interior-partner subsystems"
          .directStatement] },
    { id := .deriveEntropyIncompatibility
      premises :=
        [.entropyDecrease, .pureInteriorPair, .pairSeparation,
         .nonnegativeLateModeEntropy, .strongSubadditivity]
      conclusion := .entropyIncompatibility
      inference := .obstruction
      justification := .paperDerivation
      sources := [section2 "strong-subadditivity contradiction" .directStatement] },
    { id := .stateTypicalityAssumption
      premises := []
      conclusion := .typicality
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "random Hawking state assumption" .directStatement] },
    { id := .stateObserverKnowledge
      premises := []
      conclusion := .observerKnowledge
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "knowledge of state and S-matrix" .directStatement] },
    { id := .constructEarlyProjection
      premises :=
        [.postulate1, .oldBlackHole, .typicality,
         .observerKnowledge, .naturalLowModeAccess]
      conclusion := .earlyProjection
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section2 "early operators representing late projections"
          .directStatement,
         originalPaper
           "appendix A, approximate projection-operator calculation"
           .directStatement] },
    { id := .predictLateNumberFromEarlyRadiation
      premises := [.earlyProjection]
      conclusion := .earlyPrediction
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2
          "an observer measuring the early radiation can know the late mode's photon number"
          .directStatement] },
    { id := .evolveModeBackward
      premises := [.postulate2, .naturalLowModeAccess]
      conclusion := .backwardEvolution
      inference := .transport
      justification := .controlledApproximation
      sources := [section2 "blue-shifted backward evolution" .directStatement] },
    { id := .statePhysicalObserverMass
      premises := []
      conclusion := .physicalObserverMass
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "a physical observer has nonzero mass"
        .directStatement] },
    { id := .inferObserverBackreaction
      premises := [.physicalObserverMass]
      conclusion := .observerBackreaction
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section2
          "nonzero observer mass increases the black-hole mass and entropy after fall-in"
          .directStatement] },
    { id := .selectSeparatedWavepacket
      premises := []
      conclusion := .separatedWavepacket
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section2
          "choose a Hawking wavepacket already a finite distance from the stretched horizon when encountered"
          .directStatement] },
    { id := .assumeCausalStretchedHorizon
      premises := []
      conclusion := .causalStretchedHorizon
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section2 "assume causal stretched-horizon dynamics"
          .directStatement] },
    { id := .closeObserverBackreactionLoophole
      premises :=
        [.observerBackreaction, .postulate2, .naturalLowModeAccess,
         .separatedWavepacket, .causalStretchedHorizon]
      conclusion := .observerBackreactionScope
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2
          "the separated packet's later semiclassical evolution is unaffected by the subsequent observer merge"
          .directStatement] },
    { id := .establishModeTransmission
      premises := [.lowPartialWave]
      conclusion := .modeTransmission
      inference := .approximation
      justification := .controlledApproximation
      sources :=
        [section2 "unit transmission for selected low partial waves"
          .directStatement] },
    { id := .stateBogoliubovExpansion
      premises := []
      conclusion := .bogoliubovExpansion
      inference := .introduce
      justification := .deferredCalculation
      sources := [section2 "eq. (2.2)" .directStatement] },
    { id := .invokeBogoliubovMixing
      premises := [.bogoliubovExpansion]
      conclusion := .bogoliubovMixing
      inference := .introduce
      justification := .deferredCalculation
      sources := [section2 "nonzero C(omega) creation kernel in eq. (2.2)"
        .directStatement] },
    { id := .calculateCreationMixingNorm
      premises := [.bogoliubovExpansion, .bogoliubovMixing]
      conclusion := .positiveCreationMixingNorm
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section2 "creation term acting on the a-vacuum"
          .directStatement,
         originalPaper "appendix B, eq. (B.3)" .directStatement] },
    { id := .fixLateNumberState
      premises := [.earlyProjection]
      conclusion := .fixedLateNumber
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2 "projection onto b†b eigenspaces" .directStatement,
         section2
           "the possibility of the early measurement is enough even when it is not performed"
           .directStatement] },
    { id := .identifyZeroEigenstateDefect
      premises := []
      conclusion := .zeroEigenstateDefect
      inference := .logicalComposition
      justification := .importedResult
      sources :=
        [section2 "defining property of a b†b eigenstate"
          .reconstructedStep] },
    { id := .calculateVacuumBogoliubovDefect
      premises := []
      conclusion := .vacuumBogoliubovDefect
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section2 "eq. (2.2) creation term on the a-vacuum"
          .directStatement,
         originalPaper
           "appendix B, eq. (B.3), with the identical C(omega) creation kernel"
           .directStatement] },
    { id := .excludeInfallingVacuum
      premises :=
        [.backwardEvolution, .modeTransmission, .bogoliubovExpansion,
         .positiveCreationMixingNorm, .fixedLateNumber,
         .zeroEigenstateDefect,
         .vacuumBogoliubovDefect]
      conclusion := .nonvacuum
      inference := .obstruction
      justification := .paperDerivation
      sources :=
        [section2 "not both a-vacuum and b†b eigenstate"
          .directStatement] },
    { id := .establishMeasurementIndependence
      premises := [.nonvacuum]
      conclusion := .measurementIndependence
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section2
          "actual performance of the early-radiation measurement is unnecessary"
          .directStatement] },
    { id := .inferHighEnergyEncounter
      premises := [.nonvacuum]
      conclusion := .highEnergyEncounter
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section2 "infalling observer encounters high-energy modes"
          .directStatement] },
    { id := .deriveModeIncompatibility
      premises :=
        [.postulate4, .nonvacuum, .observerBackreaction,
         .observerBackreactionScope]
      conclusion := .modeIncompatibility
      inference := .obstruction
      justification := .paperDerivation
      sources :=
        [section2
          "Figure 1 contradiction retained after the causal separated-wavepacket loophole closure"
          .directStatement] },
    { id := .selectHighPartialWave
      premises := []
      conclusion := .highPartialWave
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section3 "a mined high partial wave distinct from the ordinary escaping low mode"
          .directStatement] },
    { id := .establishMiningExtractability
      premises := []
      conclusion := .miningExtractability
      inference := .computation
      justification := .deferredCalculation
      sources := [section3 "mining appendix result" .directStatement] },
    { id := .controlMiningBackreaction
      premises := []
      conclusion := .miningBackreaction
      inference := .approximation
      justification := .deferredCalculation
      sources := [section3 "backreaction limits rate, not extraction" .directStatement] },
    { id := .includeMiningRecord
      premises := []
      conclusion := .miningRecord
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section3 "mining equipment state is late radiation"
          .directStatement] },
    { id := .establishMiningAccess
      premises :=
        [.highPartialWave, .miningExtractability,
         .miningBackreaction, .miningRecord]
      conclusion := .miningAccess
      inference := .transport
      justification := .paperDerivation
      sources := [section3 "apply section 2 argument to mined mode" .directStatement] },
    { id := .extendFailureOfNoDrama
      premises :=
        [.postulate1, .postulate2, .oldBlackHole,
         .typicality, .observerKnowledge, .miningAccess]
      conclusion := .miningNoDramaFailure
      inference := .obstruction
      justification := .paperDerivation
      sources := [section3 "Postulate 4 violated for mined modes" .directStatement] },
    { id := .movePastScramblingTime
      premises := []
      conclusion := .afterScrambling
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "after scrambling time" .directStatement] },
    { id := .expectIntrinsicOldness
      premises := [.afterScrambling]
      conclusion := .intrinsicOldnessExpectation
      inference := .logicalComposition
      justification := .authorExpectation
      sources :=
        [section2 "if sampled degrees are typical, intrinsically old"
          .directStatement] },
    { id := .extendToEarlyBlackHole
      premises :=
        [.postulate1, .intrinsicOldnessExpectation,
         .observerKnowledge, .naturalLowModeAccess,
         .bogoliubovExpansion, .modeTransmission, .bogoliubovMixing]
      conclusion := .earlyBlackHoleAlternative
      inference := .obstruction
      justification := .authorExpectation
      sources :=
        [section2 "expect drama or novel exterior physics after scrambling"
          .directStatement] },
    { id := .stateResolutionTrilemma
      premises := [.entropyIncompatibility]
      conclusion := .resolutionTrilemma
      inference := .logicalComposition
      justification := .logicalRule
      sources :=
        [abstractSource "firewall and novel-dynamics alternatives"
          .directStatement] },
    { id := .delimitRindlerScope
      premises := []
      conclusion := .rindlerExclusion
      inference := .obstruction
      justification := .physicalPrinciple
      sources := [conclusionSource "Rindler comparison" .directStatement] },
    { id := .leaveDeSitterOpen
      premises := []
      conclusion := .deSitterOpenProblem
      inference := .obstruction
      justification := .openObligation
      sources := [conclusionSource "de Sitter question left open" .directStatement] } ]

inductive RouteId where
  | complementaritySetup
  | entropyContradiction
  | modeContradiction
  | miningExtension
  | scramblingExtension
  | resolutions
  | horizonScope
deriving DecidableEq, Repr

inductive RouteKind where
  | sharedPhysicalSetup
  | coreEntropyDerivation
  | typicalityDependentModeDerivation
  | conditionalMiningExtension
  | authorExpectedExtension
  | logicalResolutionClassification
  | scopeDelimitation
deriving DecidableEq, Repr

def complementaritySetupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .complementaritySetup
    kind := .sharedPhysicalSetup
    dependsOn := []
    steps :=
      [.statePostulate1, .statePostulate2, .statePostulate3,
       .statePostulate4, .selectOldBlackHole, .selectLowPartialWave,
       .identifyNaturalLowMode]
    outputs :=
      [.postulate1, .postulate2, .postulate3, .postulate4,
       .oldBlackHole, .lowPartialWave, .naturalLowModeAccess] }

def entropyContradictionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .entropyContradiction
    kind := .coreEntropyDerivation
    dependsOn := [.complementaritySetup]
    steps :=
      [.inferEntropyDecrease, .inferPureInteriorPair,
       .separatePurePairFromEarlyRadiation,
       .establishThermalLateMode, .deriveLateModeEntropyNonnegative,
       .invokeStrongSubadditivity,
       .deriveEntropyIncompatibility]
    outputs := [.entropyIncompatibility] }

def modeContradictionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modeContradiction
    kind := .typicalityDependentModeDerivation
    dependsOn := [.complementaritySetup]
    steps :=
      [.stateTypicalityAssumption, .stateObserverKnowledge,
       .constructEarlyProjection, .predictLateNumberFromEarlyRadiation,
       .evolveModeBackward,
       .statePhysicalObserverMass, .inferObserverBackreaction,
       .selectSeparatedWavepacket, .assumeCausalStretchedHorizon,
       .closeObserverBackreactionLoophole,
       .establishModeTransmission, .stateBogoliubovExpansion,
       .invokeBogoliubovMixing, .calculateCreationMixingNorm,
       .fixLateNumberState, .identifyZeroEigenstateDefect,
       .calculateVacuumBogoliubovDefect,
       .excludeInfallingVacuum, .establishMeasurementIndependence,
       .inferHighEnergyEncounter,
       .deriveModeIncompatibility]
    outputs :=
      [.typicality, .observerKnowledge, .earlyProjection, .earlyPrediction,
       .physicalObserverMass, .observerBackreaction,
       .separatedWavepacket, .causalStretchedHorizon,
       .observerBackreactionScope,
       .modeTransmission,
       .bogoliubovExpansion, .bogoliubovMixing,
       .positiveCreationMixingNorm,
       .measurementIndependence, .highEnergyEncounter,
       .modeIncompatibility] }

def miningExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .miningExtension
    kind := .conditionalMiningExtension
    dependsOn := [.modeContradiction]
    steps :=
      [.selectHighPartialWave, .establishMiningExtractability,
       .controlMiningBackreaction, .includeMiningRecord,
       .establishMiningAccess, .extendFailureOfNoDrama]
    outputs := [.miningNoDramaFailure] }

def scramblingExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scramblingExtension
    kind := .authorExpectedExtension
    dependsOn := [.modeContradiction]
    steps :=
      [.movePastScramblingTime, .expectIntrinsicOldness,
       .extendToEarlyBlackHole]
    outputs := [.earlyBlackHoleAlternative] }

def resolutionsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .resolutions
    kind := .logicalResolutionClassification
    dependsOn := [.entropyContradiction]
    steps := [.stateResolutionTrilemma]
    outputs := [.resolutionTrilemma] }

def horizonScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .horizonScope
    kind := .scopeDelimitation
    dependsOn := []
    steps := [.delimitRindlerScope, .leaveDeSitterOpen]
    outputs := [.rindlerExclusion, .deSitterOpenProblem] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [complementaritySetupRoute, entropyContradictionRoute,
   modeContradictionRoute, miningExtensionRoute,
   scramblingExtensionRoute, resolutionsRoute, horizonScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "AMPS 2012: Complementarity or Firewalls?"
    sources :=
      [originalPaper "arXiv v1, submitted July 12, 2012"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .entropyIncompatibility }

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
    complementaritySetupRoute.dependsOn = [] ∧
      entropyContradictionRoute.dependsOn = [.complementaritySetup] ∧
      modeContradictionRoute.dependsOn = [.complementaritySetup] ∧
      miningExtensionRoute.dependsOn = [.modeContradiction] ∧
      scramblingExtensionRoute.dependsOn = [.modeContradiction] ∧
      resolutionsRoute.dependsOn = [.entropyContradiction] ∧
      horizonScopeRoute.dependsOn = [] := by
  native_decide

private def entropy_and_mode_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .inferEntropyDecrease =
      some ([.postulate1, .oldBlackHole, .naturalLowModeAccess],
        .entropyDecrease) ∧
    argument.stepRule? .inferPureInteriorPair =
      some ([.postulate2, .postulate4], .pureInteriorPair) ∧
    argument.stepRule? .establishThermalLateMode =
      some ([.postulate2, .naturalLowModeAccess], .thermalLateMode) ∧
    argument.stepRule? .constructEarlyProjection =
      some ([.postulate1, .oldBlackHole, .typicality,
        .observerKnowledge, .naturalLowModeAccess], .earlyProjection) ∧
    argument.stepRule? .evolveModeBackward =
      some ([.postulate2, .naturalLowModeAccess], .backwardEvolution) ∧
    argument.stepRule? .closeObserverBackreactionLoophole =
      some ([.observerBackreaction, .postulate2, .naturalLowModeAccess,
        .separatedWavepacket, .causalStretchedHorizon],
        .observerBackreactionScope)

private def late_extension_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .extendFailureOfNoDrama =
      some ([.postulate1, .postulate2, .oldBlackHole,
        .typicality, .observerKnowledge, .miningAccess],
        .miningNoDramaFailure) ∧
    argument.stepRule? .extendToEarlyBlackHole =
      some ([.postulate1, .intrinsicOldnessExpectation,
        .observerKnowledge, .naturalLowModeAccess,
        .bogoliubovExpansion, .modeTransmission, .bogoliubovMixing],
        .earlyBlackHoleAlternative) ∧
    argument.stepRule? .stateResolutionTrilemma =
      some ([.entropyIncompatibility], .resolutionTrilemma)

def dependent_step_rules_name_inherited_outputs : Prop :=
  entropy_and_mode_step_rules_name_inherited_outputs ∧
    late_extension_step_rules_name_inherited_outputs

theorem dependent_steps_name_inherited_outputs :
    dependent_step_rules_name_inherited_outputs := by
  unfold dependent_step_rules_name_inherited_outputs
  constructor
  · unfold entropy_and_mode_step_rules_name_inherited_outputs
    native_decide
  · unfold late_extension_step_rules_name_inherited_outputs
    native_decide

def dependent_routes_consume_certified_predecessor_outputs_property : Prop :=
  argument.ClaimReliesOnStep
      .entropyIncompatibility .statePostulate1 ∧
    argument.ClaimReliesOnStep
      .entropyIncompatibility .statePostulate2 ∧
    argument.ClaimReliesOnStep
      .entropyIncompatibility .statePostulate4 ∧
    argument.ClaimReliesOnStep
      .modeIncompatibility .statePostulate1 ∧
    argument.ClaimReliesOnStep
      .modeIncompatibility .statePostulate2 ∧
    argument.ClaimReliesOnStep
      .modeIncompatibility .statePostulate4 ∧
    argument.ClaimReliesOnStep
      .miningNoDramaFailure .stateTypicalityAssumption ∧
    argument.ClaimReliesOnStep
      .miningNoDramaFailure .stateObserverKnowledge ∧
    argument.ClaimReliesOnStep
      .earlyBlackHoleAlternative .stateBogoliubovExpansion ∧
    argument.ClaimReliesOnStep
      .earlyBlackHoleAlternative .establishModeTransmission ∧
    argument.ClaimReliesOnStep
      .earlyBlackHoleAlternative .invokeBogoliubovMixing ∧
    argument.ClaimReliesOnStep
      .resolutionTrilemma .deriveEntropyIncompatibility

theorem dependent_routes_consume_certified_predecessor_outputs :
    dependent_routes_consume_certified_predecessor_outputs_property := by
  unfold dependent_routes_consume_certified_predecessor_outputs_property
  native_decide

/--
The mining and post-scrambling extensions reuse setup and mode-analysis
outputs, but neither is a consequence of the already-derived low-mode
contradiction itself.
-/
theorem late_extensions_do_not_consume_mode_contradiction_as_a_premise :
    argument.ClaimIndependentOfStep
        .miningNoDramaFailure .deriveModeIncompatibility ∧
      argument.ClaimIndependentOfStep
        .earlyBlackHoleAlternative .deriveModeIncompatibility := by
  native_decide

theorem early_black_hole_extension_retains_author_expectation_status :
    argument.ClaimReliesOnJustification
      .earlyBlackHoleAlternative .authorExpectation := by
  native_decide

theorem de_sitter_question_retains_open_obligation_status :
    argument.ClaimReliesOnJustification
      .deSitterOpenProblem .openObligation := by
  native_decide

theorem early_projection_retains_deferred_calculation_status :
    argument.ClaimReliesOnJustification
      .earlyProjection .deferredCalculation := by
  native_decide

theorem late_number_state_is_fixed_from_projection_not_prediction :
    ∃ step ∈ steps,
      step.id = .fixLateNumberState ∧
        step.premises = [.earlyProjection] ∧
          step.conclusion = .fixedLateNumber := by
  native_decide

theorem mode_route_records_measurement_independence :
    .measurementIndependence ∈ modeContradictionRoute.outputs := by
  decide

theorem observer_backreaction_scope_retains_backreaction_separation_and_causality :
    ∃ step ∈ steps,
      step.id = .closeObserverBackreactionLoophole ∧
        step.premises =
          [.observerBackreaction, .postulate2, .naturalLowModeAccess,
           .separatedWavepacket, .causalStretchedHorizon] ∧
          step.conclusion = .observerBackreactionScope := by
  native_decide

end PhysicsLogic.Papers.AMPS2012
