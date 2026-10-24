import PhysicsLogic.Logic.Route

/-!
# Bardeen-Cooper-Schrieffer 1957 Source Map

This auxiliary module records the order, provenance, and epistemic status of
the routes in the original paper. The proposition-valued physical semantics
are in `PhysicsLogic.Papers.BardeenCooperSchrieffer1957`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BardeenCooperSchrieffer1957

open PhysicsLogic.Logic

inductive Atom where
  | attractivePairingSetup
  | effectiveAttractionCalculation
  | netAttractivePairChannel
  | pairedGroundStateLocalSetup
  | pairedGroundStateSetup
  | variationalGroundStateCalculation
  | coherentLowerEnergyPairedState
  | persistentCurrentLocalSetup
  | persistentCurrentSetup
  | persistentCurrentCalculation
  | collectiveCurrentBarrier
  | macroscopicRearrangementRarity
  | persistentCurrentInterpretationBridge
  | qualifiedPersistentCurrent
  | zeroTemperatureGapLocalSetup
  | zeroTemperatureGapSetup
  | zeroTemperatureGapCalculation
  | gapInterpretationBridge
  | nontrivialZeroTemperatureGap
  | finiteQuasiparticleGap
  | finiteTemperatureLocalSetup
  | finiteTemperatureSetup
  | finiteTemperatureCalculation
  | zeroTemperatureGapFamilyLimit
  | gapLimitingExplanation
  | positiveSubcriticalGap
  | secondOrderTransition
  | thermodynamicSetup
  | thermodynamicCalculation
  | thermodynamicRelations
  | equilibriumEvidenceBridge
  | equilibriumAgreement
  | coherenceFactorLocalSetup
  | coherenceFactorSetup
  | coherenceFactorCalculation
  | coherenceFactorResults
  | coherenceEvidenceBridge
  | coherenceEvidenceAgreement
  | meissnerLocalSetup
  | meissnerSetup
  | electromagneticResponseCalculation
  | meissnerInterpretationBridge
  | meissnerAndNonlocalResponse
  | longWavelengthMeissnerFormulaPackage
  | penetrationEvidenceBridge
  | penetrationDepthAgreement
  | approximationScope
  | unresolvedExtensions
deriving DecidableEq, Repr

inductive ClaimId where
  | attractionSetup
  | attractionCalculation
  | pairChannel
  | groundLocalSetup
  | groundSetup
  | groundCalculation
  | lowerPairedState
  | persistentLocalSetup
  | persistentSetup
  | persistentCalculation
  | currentBarrier
  | rearrangementRarity
  | persistentBridge
  | persistentConclusion
  | gapLocalSetup
  | gapSetup
  | gapCalculation
  | gapBridge
  | gapSolution
  | finiteGap
  | temperatureLocalSetup
  | temperatureSetup
  | temperatureCalculation
  | temperatureLimit
  | limitingExplanation
  | subcriticalGap
  | transition
  | thermoSetup
  | thermoCalculation
  | thermoRelations
  | equilibriumBridge
  | equilibriumAgreement
  | coherenceLocalSetup
  | coherenceSetup
  | coherenceCalculation
  | coherenceResults
  | coherenceBridge
  | coherenceAgreement
  | responseLocalSetup
  | responseSetup
  | responseCalculation
  | meissnerBridge
  | responseResults
  | responseFormula
  | penetrationBridge
  | penetrationAgreement
  | scope
  | openExtensions
deriving DecidableEq, Repr

inductive StepId where
  | stateAttractionSetup
  | supplyAttractionCalculation
  | derivePairChannel
  | stateGroundLocalSetup
  | assembleGroundSetup
  | supplyGroundCalculation
  | deriveLowerPairedState
  | statePersistentCurrentLocalSetup
  | assemblePersistentCurrentSetup
  | supplyPersistentCurrentCalculation
  | deriveCollectiveCurrentBarrier
  | stateMacroscopicRearrangementRarity
  | statePersistentCurrentBridge
  | deriveQualifiedPersistentCurrent
  | stateGapLocalSetup
  | assembleGapSetup
  | supplyGapCalculation
  | stateGapBridge
  | deriveGapSolution
  | deriveFiniteGap
  | stateTemperatureLocalSetup
  | assembleTemperatureSetup
  | supplyTemperatureCalculation
  | supplyTemperatureFamilyLimit
  | deriveSubcriticalGap
  | deriveTransition
  | deriveGapLimitingExplanation
  | assembleThermoSetup
  | supplyThermoCalculation
  | deriveThermoRelations
  | stateEquilibriumBridge
  | deriveEquilibriumAgreement
  | stateCoherenceLocalSetup
  | assembleCoherenceSetup
  | supplyCoherenceCalculation
  | deriveCoherenceResults
  | stateCoherenceBridge
  | deriveCoherenceAgreement
  | stateResponseLocalSetup
  | assembleResponseSetup
  | supplyResponseCalculation
  | stateMeissnerBridge
  | deriveResponseResults
  | retainResponseFormulaPackage
  | statePenetrationBridge
  | derivePenetrationAgreement
  | stateApproximationScope
  | retainOpenExtensions
deriving DecidableEq, Repr

inductive RouteId where
  | attractivePairing
  | pairedGroundState
  | persistentCurrent
  | zeroTemperatureGap
  | finiteTemperatureTransition
  | thermodynamics
  | coherenceFactors
  | electromagneticResponse
  | approximationBoundary
deriving DecidableEq, Repr

inductive RouteKind where
  | phononScreenedCoulombCompetition
  | coherentVariationalPairing
  | metastablePersistentCurrent
  | selfConsistentSpectralGap
  | thermalGapClosure
  | equilibriumThermodynamics
  | transitionMatrixCoherence
  | meissnerAndPippardResponse
  | unresolvedModelScope
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "J. Bardeen, L. N. Cooper, and J. R. Schrieffer, Theory of Superconductivity, Physical Review 108 (1957) 1175-1204"
    locator := locator
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review p. " ++ toString page ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .attractionSetup .attractivePairingSetup .setupPremise
      [journalPage 1176
        "virtual-phonon attraction, screened Coulomb repulsion, and opposite-momentum opposite-spin pair channel"],
    paperClaim .attractionCalculation .effectiveAttractionCalculation
      .intermediate
      [journalPage 1179
        "equations (2.4)-(2.14) evaluate the phonon-mediated matrix element and the net interaction"
        .reconstructedStep],
    paperClaim .pairChannel .netAttractivePairChannel .mainConclusion
      [journalPage 1175
        "superconductivity is favorable when the attractive interaction dominates the screened repulsion",
       journalPage 1180
        "the reduced interaction retains transitions of zero-total-momentum pairs"],

    paperClaim .groundLocalSetup .pairedGroundStateLocalSetup .setupPremise
      [journalPage 1180
        "state the coherent fixed-particle-number spin-singlet variational ansatz on the selected pair channel"],
    paperClaim .groundSetup .pairedGroundStateSetup .intermediate
      [journalPage 1180
        "equations (2.16)-(2.19) introduce the coherent superposition on the previously selected opposite-momentum, opposite-spin, zero-total-momentum pair channel"],
    paperClaim .groundCalculation .variationalGroundStateCalculation
      .intermediate
      [journalPage 1181
        "equations (2.20)-(2.40) minimize the variational energy"
        .reconstructedStep],
    paperClaim .lowerPairedState .coherentLowerEnergyPairedState
      .mainConclusion
      [journalPage 1182
        "equations (2.42)-(2.46) give a lower-energy spin-singlet paired state while retaining the selected pair channel and reduced pair-transition Hamiltonian"],

    paperClaim .persistentLocalSetup .persistentCurrentLocalSetup
      .setupPremise
      [journalPage 1177
        "state the common nonzero pair momentum and current-carrying paired-state inputs"],
    paperClaim .persistentSetup .persistentCurrentSetup .intermediate
      [journalPage 1177
        "a current-carrying paired state has one common nonzero pair momentum q and a current fixed by q",
       journalPage 1180
        "states with current flow use pairs whose common total momentum is q"],
    paperClaim .persistentCalculation .persistentCurrentCalculation
      .intermediate
      [journalPage 1177
        "the free energy has a metastable minimum at fixed q; ordinary single-electron scattering does not change the q common to all virtual pairs"
        .reconstructedStep],
    paperClaim .currentBarrier .collectiveCurrentBarrier .intermediate
      [journalPage 1177
        "changing the common pair momentum requires a rearrangement involving a majority of the electrons"],
    paperClaim .rearrangementRarity .macroscopicRearrangementRarity
      .intermediate
      [journalPage 1178
        "such majority-electron rearrangements are described as presumably extremely rare"],
    paperClaim .persistentBridge .persistentCurrentInterpretationBridge
      .intermediate
      [journalPage 1178
        "rarity of the collective momentum-changing process is used to interpret the state as metastable and persistent"
        .reconstructedStep],
    paperClaim .persistentConclusion .qualifiedPersistentCurrent
      .mainConclusion
      [journalPage 1178
        "the metastable current-carrying state is expected to persist indefinitely; this is a qualitative argument, not the later uncompleted transport calculation"],

    paperClaim .gapLocalSetup .zeroTemperatureGapLocalSetup .setupPremise
      [journalPage 1182
        "state the valid zero-temperature weak-coupling gap problem and selected excitation"],
    paperClaim .gapSetup .zeroTemperatureGapSetup .intermediate
      [journalPage 1182
        "weak-coupling zero-temperature gap equation and quasiparticle construction"],
    paperClaim .gapCalculation .zeroTemperatureGapCalculation .intermediate
      [journalPage 1182
        "equation (2.40) gives epsilon_0 = hbar omega / sinh(1/(N(0)V)) for the selected constant-matrix-element phonon shell"
        .reconstructedStep,
       journalPage 1183
        "equations (2.49)-(2.50) give the square-root quasiparticle energy and the minimum pair-breaking threshold 2 epsilon_0"
        .reconstructedStep],
    paperClaim .gapBridge .gapInterpretationBridge .intermediate
      [journalPage 1183
        "the nonzero self-consistent solution is interpreted as a finite gap in the superconducting excitation spectrum"
        .reconstructedStep],
    paperClaim .gapSolution .nontrivialZeroTemperatureGap .intermediate
      [journalPage 1182
        "equation (2.40) yields a strictly positive gap from positive density of states, attractive matrix element, and phonon cutoff"],
    paperClaim .finiteGap .finiteQuasiparticleGap .mainConclusion
      [journalPage 1183
        "equation (2.50) bounds every selected quasiparticle energy below by the positive gap, while equation (2.49) gives an attained two-quasiparticle energy minimum of 2 epsilon_0 at the Fermi surface"],

    paperClaim .temperatureLocalSetup .finiteTemperatureLocalSetup
      .setupPremise
      [journalPage 1184
        "state the finite-temperature paired state, selected subcritical temperature, and gap-family inputs"],
    paperClaim .temperatureSetup .finiteTemperatureSetup .intermediate
      [journalPage 1184
        "finite-temperature quasiparticle occupations and free-energy variation, equations (3.1)-(3.18)"],
    paperClaim .temperatureCalculation .finiteTemperatureCalculation
      .intermediate
      [journalPage 1185
        "equations (3.16)-(3.27): the actual variational free energy, Fermi occupations, and undivided gap equation; minimization uses the pair-amplitude derivative and kernel order"
        .reconstructedStep,
       journalPage 1186
        "equations (3.28)-(3.35): the critical integral is a limit of positive-gap solutions; the square-root law is asymptotic and thermal integration to infinity is an approximation"
        .reconstructedStep,
       journalPage 1187
        "equations (3.45)-(3.49): actual entropy derivatives and the squared-gap slope determine the heat jump; the finite-shell reconstruction retains the cutoff tail"
        .reconstructedStep],
    paperClaim .temperatureLimit .zeroTemperatureGapFamilyLimit .intermediate
      [journalPage 1185
        "equations (3.27)-(3.30) and Fig. 1 connect the temperature-dependent gap to its zero-temperature value"
        .reconstructedStep],
    paperClaim .subcriticalGap .positiveSubcriticalGap .intermediate
      [journalPage 1186
        "below Tc the positive gap solution minimizes the free energy"],
    paperClaim .transition .secondOrderTransition .mainConclusion
      [journalPage 1186
        "equation (3.31) gives leading square-root gap closure; zero gap recovers normal Fermi occupations",
       journalPage 1187
        "equations (3.45)-(3.50) separately supply the positive heat-capacity discontinuity at the zero-field transition; gap closure alone does not supply it"
        .reconstructedStep],
    paperClaim .limitingExplanation .gapLimitingExplanation
      .mainConclusion
      [journalPage 1185
        "equations (3.27)-(3.30) identify the zero-temperature member of the temperature-dependent gap family"
        .reconstructedStep,
       journalPage 1186
        "the finite-temperature free-energy calculation retains a positive selected gap below Tc while closure is treated separately at Tc"
        .reconstructedStep],

    paperClaim .thermoSetup .thermodynamicSetup .intermediate
      [journalPage 1186
        "the zero-temperature gap and finite-temperature transition supply the thermodynamic calculation"],
    paperClaim .thermoCalculation .thermodynamicCalculation .intermediate
      [journalPage 1186
        "equations (3.30)-(3.50) calculate the universal gap ratio, critical field, and specific heat"
        .reconstructedStep],
    paperClaim .thermoRelations .thermodynamicRelations .mainConclusion
      [journalPage 1186
        "2 epsilon0/(k Tc)=3.50 and Tc has conditional phonon isotope scaling when the electronic factor is fixed",
       journalPage 1187
        "Hc is fixed by the free-energy difference and the specific-heat jump ratio is 1.52",
       journalPage 1188
        "the low-temperature electronic specific heat is activated"],
    paperClaim .equilibriumBridge .equilibriumEvidenceBridge .evidence
      [journalPage 1187
        "critical-field and specific-heat curves are compared with experiment"],
    paperClaim .equilibriumAgreement .equilibriumAgreement .mainConclusion
      [journalPage 1198
        "calculated equilibrium properties agree quantitatively within the idealized model's stated accuracy"],

    paperClaim .coherenceLocalSetup .coherenceFactorLocalSetup
      .setupPremise
      [journalPage 1188
        "state the excited-state correspondence and process-dependent coherence cases"],
    paperClaim .coherenceSetup .coherenceFactorSetup .intermediate
      [journalPage 1188
        "Section IV constructs orthogonal excited states and their relation to normal Bloch excitations"],
    paperClaim .coherenceCalculation .coherenceFactorCalculation
      .intermediate
      [journalPage 1189
        "equations (4.5)-(4.28) evaluate matrix elements and coherence factors"
        .reconstructedStep],
    paperClaim .coherenceResults .coherenceFactorResults .mainConclusion
      [journalPage 1191
        "case-I and case-II matrix elements have different coherence factors; ultrasonic absorption is case I while nuclear-spin relaxation and electromagnetic absorption are case II",
       journalPage 1192
        "zero-temperature electromagnetic absorption requires the pair-breaking threshold, and the transverse current calculation uses the case-II sign"],
    paperClaim .coherenceBridge .coherenceEvidenceBridge .evidence
      [journalPage 1191
        "nuclear-spin relaxation and ultrasonic or electromagnetic absorption distinguish the coherence cases"],
    paperClaim .coherenceAgreement .coherenceEvidenceAgreement
      .mainConclusion
      [journalPage 1191
        "the characteristic coherence effects are reported as experimentally verified"],

    paperClaim .responseLocalSetup .meissnerLocalSetup .setupPremise
      [journalPage 1192
        "state the static transverse linear-response inputs and current decomposition"],
    paperClaim .responseSetup .meissnerSetup .intermediate
      [journalPage 1192
        "Section V states the transverse linear electromagnetic response problem"],
    paperClaim .responseCalculation .electromagneticResponseCalculation
      .intermediate
      [journalPage 1194
        "equations (5.22), (5.25)-(5.29) retain the paramagnetic, diamagnetic, total-current, endpoint-ratio, and gapless-cancellation formulas"
        .reconstructedStep,
       journalPage 1193
        "the fixed transverse gauge and diamagnetic term (5.14) precede the actual long-wavelength current limit; footnote 36a qualifies the omitted transverse collective correction",
       journalPage 1194
        "equation (5.25) differentiates the finite-temperature gap epsilon_0(T) with respect to beta, not the zero-temperature gap value",
       journalPage 1195
        "equations (5.30)-(5.45) derive the nonlocal current kernel"],
    paperClaim .meissnerBridge .meissnerInterpretationBridge
      .intermediate
      [journalPage 1194
        "the long-wavelength opposing current is interpreted as bulk field expulsion"
        .reconstructedStep],
    paperClaim .responseResults .meissnerAndNonlocalResponse
      .mainConclusion
      [journalPage 1194
        "the selected long-wavelength current formula package gives the opposing current and the superconducting phase exhibits the Meissner effect",
       journalPage 1195
        "the pure-metal current kernel has the Pippard nonlocal form"],
    paperClaim .responseFormula .longWavelengthMeissnerFormulaPackage
      .intermediate
      [journalPage 1194
        "retain equations (5.22), (5.25)-(5.29) as the selected long-wavelength current formula package"],
    paperClaim .penetrationBridge .penetrationEvidenceBridge .evidence
      [journalPage 1196
        "the calculated penetration depth and temperature dependence are compared with measurements"],
    paperClaim .penetrationAgreement .penetrationDepthAgreement
      .mainConclusion
      [journalPage 1197
        "calculated and measured penetration depths are reported in quantitative agreement"],

    paperClaim .scope .approximationScope .setupPremise
      [journalPage 1178
        "the model uses isotropy, a constant matrix element and energy shell, weak coupling, and retained zero-momentum pair transitions"],
    paperClaim .openExtensions .unresolvedExtensions .mainConclusion
      [journalPage 1198
        "state-dependent interaction regions, repulsion outside the shell, diagonal self-energy shifts, transport, impurity coherence corrections, paramagnetic susceptibility, higher phonon orders, and exactness of the variational ground state remain outside the completed calculation"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateAttractionSetup, premises := [],
      conclusion := .attractionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAttractionCalculation, premises := [],
      conclusion := .attractionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePairChannel,
      premises := [.attractionSetup, .attractionCalculation],
      conclusion := .pairChannel, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGroundLocalSetup, premises := [],
      conclusion := .groundLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleGroundSetup,
      premises := [.pairChannel, .groundLocalSetup],
      conclusion := .groundSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyGroundCalculation, premises := [],
      conclusion := .groundCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLowerPairedState,
      premises := [.groundSetup, .groundCalculation],
      conclusion := .lowerPairedState, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePersistentCurrentLocalSetup, premises := [],
      conclusion := .persistentLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assemblePersistentCurrentSetup,
      premises := [.pairChannel, .persistentLocalSetup],
      conclusion := .persistentSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyPersistentCurrentCalculation, premises := [],
      conclusion := .persistentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCollectiveCurrentBarrier,
      premises := [.persistentSetup, .persistentCalculation],
      conclusion := .currentBarrier, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateMacroscopicRearrangementRarity, premises := [],
      conclusion := .rearrangementRarity, inference := .introduce,
      justification := .authorExpectation },
    { id := .statePersistentCurrentBridge, premises := [],
      conclusion := .persistentBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveQualifiedPersistentCurrent,
      premises := [.currentBarrier, .rearrangementRarity,
        .persistentBridge],
      conclusion := .persistentConclusion,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGapLocalSetup, premises := [],
      conclusion := .gapLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleGapSetup,
      premises := [.lowerPairedState, .gapLocalSetup],
      conclusion := .gapSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyGapCalculation, premises := [],
      conclusion := .gapCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGapSolution,
      premises := [.gapSetup, .gapCalculation],
      conclusion := .gapSolution, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateGapBridge, premises := [],
      conclusion := .gapBridge, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .deriveFiniteGap,
      premises := [.gapSolution, .gapSetup, .gapCalculation, .gapBridge],
      conclusion := .finiteGap, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTemperatureLocalSetup, premises := [],
      conclusion := .temperatureLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleTemperatureSetup,
      premises := [.finiteGap, .temperatureLocalSetup],
      conclusion := .temperatureSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyTemperatureCalculation, premises := [],
      conclusion := .temperatureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyTemperatureFamilyLimit, premises := [],
      conclusion := .temperatureLimit, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSubcriticalGap,
      premises := [.temperatureSetup, .temperatureCalculation],
      conclusion := .subcriticalGap, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveTransition,
      premises := [.temperatureSetup, .temperatureCalculation],
      conclusion := .transition, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveGapLimitingExplanation,
      premises := [.gapSetup, .gapCalculation, .gapBridge,
        .temperatureSetup, .temperatureCalculation, .temperatureLimit],
      conclusion := .limitingExplanation,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleThermoSetup,
      premises := [.gapSolution, .transition],
      conclusion := .thermoSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyThermoCalculation, premises := [],
      conclusion := .thermoCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveThermoRelations,
      premises := [.thermoSetup, .thermoCalculation],
      conclusion := .thermoRelations, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateEquilibriumBridge, premises := [],
      conclusion := .equilibriumBridge, inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .deriveEquilibriumAgreement,
      premises := [.thermoRelations, .equilibriumBridge],
      conclusion := .equilibriumAgreement,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCoherenceLocalSetup, premises := [],
      conclusion := .coherenceLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleCoherenceSetup,
      premises := [.finiteGap, .coherenceLocalSetup],
      conclusion := .coherenceSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyCoherenceCalculation, premises := [],
      conclusion := .coherenceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCoherenceResults,
      premises := [.coherenceSetup, .coherenceCalculation],
      conclusion := .coherenceResults, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateCoherenceBridge, premises := [],
      conclusion := .coherenceBridge, inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .deriveCoherenceAgreement,
      premises := [.coherenceResults, .coherenceBridge],
      conclusion := .coherenceAgreement,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateResponseLocalSetup, premises := [],
      conclusion := .responseLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleResponseSetup,
      premises := [.coherenceResults, .responseLocalSetup],
      conclusion := .responseSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyResponseCalculation, premises := [],
      conclusion := .responseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateMeissnerBridge, premises := [],
      conclusion := .meissnerBridge, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .deriveResponseResults,
      premises := [.responseSetup, .responseCalculation, .meissnerBridge],
      conclusion := .responseResults, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainResponseFormulaPackage,
      premises := [.responseResults],
      conclusion := .responseFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .statePenetrationBridge, premises := [],
      conclusion := .penetrationBridge, inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .derivePenetrationAgreement,
      premises := [.responseResults, .penetrationBridge],
      conclusion := .penetrationAgreement,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateApproximationScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .retainOpenExtensions, premises := [.scope],
      conclusion := .openExtensions, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateAttractionSetup =>
      [journalPage 1176 "state phonon attraction and screened repulsion"
        .reconstructedStep]
  | .supplyAttractionCalculation =>
      [journalPage 1179 "calculate the effective interaction"
        .reconstructedStep]
  | .derivePairChannel =>
      [journalPage 1180 "select the net attractive zero-momentum pair channel"
        .reconstructedStep]
  | .stateGroundLocalSetup =>
      [journalPage 1180
        "state the local coherent variational ansatz"
        .reconstructedStep]
  | .assembleGroundSetup =>
      [journalPage 1180
        "assemble the selected pair channel with the coherent variational ansatz"
        .reconstructedStep]
  | .supplyGroundCalculation =>
      [journalPage 1181 "minimize the paired-state energy"
        .reconstructedStep]
  | .deriveLowerPairedState =>
      [journalPage 1182 "derive the lower nonperturbative singlet state"
        .reconstructedStep]
  | .statePersistentCurrentLocalSetup =>
      [journalPage 1177
        "state the local common-momentum current-carrying inputs"
        .reconstructedStep]
  | .assemblePersistentCurrentSetup =>
      [journalPage 1177
        "assemble the lower paired state with the common-momentum current setup"
        .reconstructedStep]
  | .supplyPersistentCurrentCalculation =>
      [journalPage 1177
        "calculate the fixed-q free-energy minimum and single-scattering obstruction"
        .reconstructedStep]
  | .deriveCollectiveCurrentBarrier =>
      [journalPage 1177
        "derive the macroscopic rearrangement requirement for changing q"
        .reconstructedStep]
  | .stateMacroscopicRearrangementRarity =>
      [journalPage 1178
        "retain the authors' presumption that collective changes are extremely rare"]
  | .statePersistentCurrentBridge =>
      [journalPage 1178
        "interpret the rare collective-change channel as metastability"
        .reconstructedStep]
  | .deriveQualifiedPersistentCurrent =>
      [journalPage 1178
        "retain the qualified expectation of persistent current"
        .reconstructedStep]
  | .stateGapLocalSetup =>
      [journalPage 1182 "state the local zero-temperature weak-coupling gap inputs"
        .reconstructedStep]
  | .assembleGapSetup =>
      [journalPage 1182 "assemble the lower paired state with the gap problem"
        .reconstructedStep]
  | .supplyGapCalculation =>
      [journalPage 1183 "calculate quasiparticle and pair-breaking energies"
        .reconstructedStep]
  | .stateGapBridge =>
      [journalPage 1183 "identify the self-consistent solution with a spectral gap"
        .reconstructedStep]
  | .deriveGapSolution =>
      [journalPage 1182 "retain the nonzero gap-equation solution"
        .reconstructedStep]
  | .deriveFiniteGap =>
      [journalPage 1183 "derive the finite quasiparticle gap"
        .reconstructedStep]
  | .stateTemperatureLocalSetup =>
      [journalPage 1184 "state the local finite-temperature variational inputs"
        .reconstructedStep]
  | .assembleTemperatureSetup =>
      [journalPage 1184 "assemble the finite zero-temperature gap with the thermal problem"
        .reconstructedStep]
  | .supplyTemperatureCalculation =>
      [journalPage 1185 "solve the finite-temperature gap equation"
        .reconstructedStep]
  | .supplyTemperatureFamilyLimit =>
      [journalPage 1185
        "calculate the zero-temperature member of the temperature-dependent gap family"
        .reconstructedStep]
  | .deriveSubcriticalGap =>
      [journalPage 1186 "derive the free-energy-minimizing subcritical gap"
        .reconstructedStep]
  | .deriveTransition =>
      [journalPage 1186
        "derive the square-root continuous gap closure and normal-state recovery"
        .reconstructedStep]
  | .deriveGapLimitingExplanation =>
      [journalPage 1185
        "combine the zero-temperature family limit with the selected finite-temperature gap calculation"
        .reconstructedStep]
  | .assembleThermoSetup =>
      [journalPage 1186 "assemble the gap and transition inputs"
        .reconstructedStep]
  | .supplyThermoCalculation =>
      [journalPage 1187 "evaluate equilibrium thermodynamic quantities"
        .reconstructedStep]
  | .deriveThermoRelations =>
      [journalPage 1187 "derive the gap, field, and heat-capacity relations"
        .reconstructedStep]
  | .stateEquilibriumBridge =>
      [journalPage 1187 "state the empirical comparison"
        .reconstructedStep]
  | .deriveEquilibriumAgreement =>
      [journalPage 1198 "retain the qualified equilibrium agreement"
        .reconstructedStep]
  | .stateCoherenceLocalSetup =>
      [journalPage 1188 "state the local excited-state matrix-element inputs"
        .reconstructedStep]
  | .assembleCoherenceSetup =>
      [journalPage 1188 "assemble the finite gap with the matrix-element problem"
        .reconstructedStep]
  | .supplyCoherenceCalculation =>
      [journalPage 1190 "calculate the coherence factors"
        .reconstructedStep]
  | .deriveCoherenceResults =>
      [journalPage 1191 "derive process-dependent transition probabilities"
        .reconstructedStep]
  | .stateCoherenceBridge =>
      [journalPage 1191 "state the experimental coherence comparison"
        .reconstructedStep]
  | .deriveCoherenceAgreement =>
      [journalPage 1191 "retain the reported coherence-effect agreement"
        .reconstructedStep]
  | .stateResponseLocalSetup =>
      [journalPage 1192 "state the local transverse linear-response inputs"
        .reconstructedStep]
  | .assembleResponseSetup =>
      [journalPage 1192 "assemble the coherence result with the transverse response problem"
        .reconstructedStep]
  | .supplyResponseCalculation =>
      [journalPage 1195 "calculate the local and nonlocal current kernels"
        .reconstructedStep]
  | .stateMeissnerBridge =>
      [journalPage 1194 "interpret the opposing current as field expulsion"
        .reconstructedStep]
  | .deriveResponseResults =>
      [journalPage 1195 "derive Meissner screening and the Pippard kernel"
        .reconstructedStep]
  | .retainResponseFormulaPackage =>
      [journalPage 1194
        "retain the selected equations (5.22), (5.25)-(5.29) formula package"
        .reconstructedStep]
  | .statePenetrationBridge =>
      [journalPage 1196 "state the penetration-depth comparison"
        .reconstructedStep]
  | .derivePenetrationAgreement =>
      [journalPage 1197 "retain quantitative penetration-depth agreement"
        .reconstructedStep]
  | .stateApproximationScope =>
      [journalPage 1178 "state the idealized weak-coupling model boundary"
        .reconstructedStep]
  | .retainOpenExtensions =>
      [journalPage 1198 "retain the explicitly uncompleted extensions"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def attractivePairingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .attractivePairing
    kind := .phononScreenedCoulombCompetition
    dependsOn := []
    steps :=
      [.stateAttractionSetup, .supplyAttractionCalculation,
        .derivePairChannel]
    outputs := [.pairChannel] }

def pairedGroundStateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pairedGroundState
    kind := .coherentVariationalPairing
    dependsOn := [.attractivePairing]
    steps :=
      [.stateGroundLocalSetup, .assembleGroundSetup,
        .supplyGroundCalculation, .deriveLowerPairedState]
    outputs := [.lowerPairedState] }

def persistentCurrentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .persistentCurrent
    kind := .metastablePersistentCurrent
    dependsOn := [.attractivePairing]
    steps :=
      [.statePersistentCurrentLocalSetup, .assemblePersistentCurrentSetup,
        .supplyPersistentCurrentCalculation, .deriveCollectiveCurrentBarrier,
          .stateMacroscopicRearrangementRarity,
          .statePersistentCurrentBridge,
          .deriveQualifiedPersistentCurrent]
    outputs := [.currentBarrier, .persistentConclusion] }

def zeroTemperatureGapRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .zeroTemperatureGap
    kind := .selfConsistentSpectralGap
    dependsOn := [.pairedGroundState]
    steps :=
      [.stateGapLocalSetup, .assembleGapSetup, .supplyGapCalculation,
        .deriveGapSolution, .stateGapBridge, .deriveFiniteGap]
    outputs := [.gapSetup, .gapCalculation, .gapBridge, .gapSolution,
      .finiteGap] }

def finiteTemperatureTransitionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteTemperatureTransition
    kind := .thermalGapClosure
    dependsOn := [.zeroTemperatureGap]
    steps :=
      [.stateTemperatureLocalSetup, .assembleTemperatureSetup,
        .supplyTemperatureCalculation, .supplyTemperatureFamilyLimit,
          .deriveSubcriticalGap, .deriveTransition,
          .deriveGapLimitingExplanation]
    outputs := [.temperatureLimit, .subcriticalGap, .transition,
      .limitingExplanation] }

def thermodynamicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermodynamics
    kind := .equilibriumThermodynamics
    dependsOn := [.finiteTemperatureTransition]
    steps :=
      [.assembleThermoSetup, .supplyThermoCalculation,
        .deriveThermoRelations, .stateEquilibriumBridge,
        .deriveEquilibriumAgreement]
    outputs := [.thermoRelations, .equilibriumAgreement] }

def coherenceFactorsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coherenceFactors
    kind := .transitionMatrixCoherence
    dependsOn := [.zeroTemperatureGap]
    steps :=
      [.stateCoherenceLocalSetup, .assembleCoherenceSetup,
        .supplyCoherenceCalculation, .deriveCoherenceResults,
          .stateCoherenceBridge, .deriveCoherenceAgreement]
    outputs := [.coherenceResults, .coherenceAgreement] }

def electromagneticResponseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .electromagneticResponse
    kind := .meissnerAndPippardResponse
    dependsOn := [.coherenceFactors]
    steps :=
      [.stateResponseLocalSetup, .assembleResponseSetup,
        .supplyResponseCalculation, .stateMeissnerBridge,
          .deriveResponseResults, .retainResponseFormulaPackage,
          .statePenetrationBridge,
          .derivePenetrationAgreement]
    outputs := [.responseFormula, .responseResults, .penetrationAgreement] }

def approximationBoundaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .approximationBoundary
    kind := .unresolvedModelScope
    dependsOn := []
    steps := [.stateApproximationScope, .retainOpenExtensions]
    outputs := [.openExtensions] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [attractivePairingRoute, pairedGroundStateRoute, persistentCurrentRoute,
    zeroTemperatureGapRoute, finiteTemperatureTransitionRoute,
    thermodynamicsRoute, coherenceFactorsRoute,
    electromagneticResponseRoute, approximationBoundaryRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Bardeen-Cooper-Schrieffer theory of superconductivity (1957)"
    sources :=
      [originalPaper "complete original article, pp. 1175-1204"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .responseResults }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    attractivePairingRoute.dependsOn = [] ∧
      pairedGroundStateRoute.dependsOn = [.attractivePairing] ∧
      persistentCurrentRoute.dependsOn = [.attractivePairing] ∧
      zeroTemperatureGapRoute.dependsOn = [.pairedGroundState] ∧
      finiteTemperatureTransitionRoute.dependsOn = [.zeroTemperatureGap] ∧
      thermodynamicsRoute.dependsOn = [.finiteTemperatureTransition] ∧
      coherenceFactorsRoute.dependsOn = [.zeroTemperatureGap] ∧
      electromagneticResponseRoute.dependsOn = [.coherenceFactors] ∧
      approximationBoundaryRoute.dependsOn = [] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds attractivePairingRoute = [] ∧
      routedArgument.routeDependencyIds pairedGroundStateRoute =
        [.attractivePairing] ∧
      routedArgument.routeDependencyIds persistentCurrentRoute =
        [.attractivePairing] ∧
      routedArgument.routeDependencyIds zeroTemperatureGapRoute =
        [.pairedGroundState, .attractivePairing] ∧
      routedArgument.routeDependencyIds finiteTemperatureTransitionRoute =
        [.zeroTemperatureGap, .pairedGroundState,
          .attractivePairing] ∧
      routedArgument.routeDependencyIds thermodynamicsRoute =
        [.finiteTemperatureTransition, .zeroTemperatureGap,
          .pairedGroundState, .attractivePairing] ∧
      routedArgument.routeDependencyIds coherenceFactorsRoute =
        [.zeroTemperatureGap, .pairedGroundState,
          .attractivePairing] ∧
      routedArgument.routeDependencyIds electromagneticResponseRoute =
        [.coherenceFactors, .zeroTemperatureGap,
          .pairedGroundState, .attractivePairing] ∧
      routedArgument.routeDependencyIds approximationBoundaryRoute = [] := by
  native_decide

theorem routes_expose_declared_dependency_outputs :
    attractivePairingRoute.outputs = [.pairChannel] ∧
      pairedGroundStateRoute.outputs = [.lowerPairedState] ∧
      persistentCurrentRoute.outputs =
        [.currentBarrier, .persistentConclusion] ∧
      zeroTemperatureGapRoute.outputs =
        [.gapSetup, .gapCalculation, .gapBridge, .gapSolution,
          .finiteGap] ∧
      finiteTemperatureTransitionRoute.outputs =
        [.temperatureLimit, .subcriticalGap, .transition,
          .limitingExplanation] ∧
      thermodynamicsRoute.outputs =
        [.thermoRelations, .equilibriumAgreement] ∧
      coherenceFactorsRoute.outputs =
        [.coherenceResults, .coherenceAgreement] ∧
      electromagneticResponseRoute.outputs =
        [.responseFormula, .responseResults, .penetrationAgreement] ∧
      approximationBoundaryRoute.outputs = [.openExtensions] := by
  native_decide

theorem electromagnetic_response_route_exposes_section_five_formula_package :
    electromagneticResponseRoute.steps =
        [.stateResponseLocalSetup, .assembleResponseSetup,
          .supplyResponseCalculation, .stateMeissnerBridge,
          .deriveResponseResults, .retainResponseFormulaPackage,
          .statePenetrationBridge, .derivePenetrationAgreement] ∧
      electromagneticResponseRoute.outputs =
        [.responseFormula, .responseResults, .penetrationAgreement] ∧
      argument.stepRule? .retainResponseFormulaPackage =
        some ([.responseResults], .responseFormula) ∧
      argument.ClaimReliesOnStep
        .responseFormula .deriveResponseResults := by
  native_decide

theorem every_claim_has_primary_source :
    argument.claims.all fun claim => !claim.sources.isEmpty := by
  decide

theorem every_step_has_primary_source :
    argument.steps.all fun step => !step.sources.isEmpty := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyAttractionCalculation =
        some ([], .attractionCalculation) ∧
      argument.stepRule? .supplyGroundCalculation =
        some ([], .groundCalculation) ∧
      argument.stepRule? .supplyPersistentCurrentCalculation =
        some ([], .persistentCalculation) ∧
      argument.stepRule? .supplyGapCalculation =
        some ([], .gapCalculation) ∧
      argument.stepRule? .supplyTemperatureCalculation =
        some ([], .temperatureCalculation) ∧
      argument.stepRule? .supplyTemperatureFamilyLimit =
        some ([], .temperatureLimit) ∧
      argument.stepRule? .supplyThermoCalculation =
        some ([], .thermoCalculation) ∧
      argument.stepRule? .supplyCoherenceCalculation =
        some ([], .coherenceCalculation) ∧
      argument.stepRule? .supplyResponseCalculation =
        some ([], .responseCalculation) := by
  decide

theorem interpretation_and_evidence_bridges_are_independent_hypotheses :
    argument.stepRule? .statePersistentCurrentBridge =
        some ([], .persistentBridge) ∧
      argument.stepRule? .stateGapBridge =
        some ([], .gapBridge) ∧
      argument.stepRule? .stateEquilibriumBridge =
        some ([], .equilibriumBridge) ∧
      argument.stepRule? .stateCoherenceBridge =
        some ([], .coherenceBridge) ∧
      argument.stepRule? .stateMeissnerBridge =
        some ([], .meissnerBridge) ∧
      argument.stepRule? .statePenetrationBridge =
        some ([], .penetrationBridge) := by
  decide

theorem root_local_and_expectation_inputs_are_independent_hypotheses :
    argument.stepRule? .stateAttractionSetup =
        some ([], .attractionSetup) ∧
      argument.stepRule? .stateGroundLocalSetup =
        some ([], .groundLocalSetup) ∧
      argument.stepRule? .statePersistentCurrentLocalSetup =
        some ([], .persistentLocalSetup) ∧
      argument.stepRule? .stateGapLocalSetup =
        some ([], .gapLocalSetup) ∧
      argument.stepRule? .stateTemperatureLocalSetup =
        some ([], .temperatureLocalSetup) ∧
      argument.stepRule? .stateCoherenceLocalSetup =
        some ([], .coherenceLocalSetup) ∧
      argument.stepRule? .stateResponseLocalSetup =
        some ([], .responseLocalSetup) ∧
      argument.stepRule? .stateMacroscopicRearrangementRarity =
        some ([], .rearrangementRarity) ∧
      argument.stepRule? .stateApproximationScope =
        some ([], .scope) := by
  decide

theorem dependent_setup_assembly_steps_name_all_selected_inputs :
    argument.stepRule? .assembleGroundSetup =
        some ([.pairChannel, .groundLocalSetup], .groundSetup) ∧
      argument.stepRule? .assemblePersistentCurrentSetup =
        some ([.pairChannel, .persistentLocalSetup],
          .persistentSetup) ∧
      argument.stepRule? .assembleGapSetup =
        some ([.lowerPairedState, .gapLocalSetup], .gapSetup) ∧
      argument.stepRule? .assembleTemperatureSetup =
        some ([.finiteGap, .temperatureLocalSetup],
          .temperatureSetup) ∧
      argument.stepRule? .assembleThermoSetup =
        some ([.gapSolution, .transition], .thermoSetup) ∧
      argument.stepRule? .assembleCoherenceSetup =
        some ([.finiteGap, .coherenceLocalSetup], .coherenceSetup) ∧
      argument.stepRule? .assembleResponseSetup =
        some ([.coherenceResults, .responseLocalSetup],
          .responseSetup) := by
  decide

theorem persistent_current_setup_consumes_pair_channel_not_ground_state :
    argument.stepRule? .assemblePersistentCurrentSetup =
        some ([.pairChannel, .persistentLocalSetup],
          .persistentSetup) ∧
      ¬argument.ClaimReliesOnStep
        .persistentSetup .deriveLowerPairedState := by
  native_decide

theorem result_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .derivePairChannel =
        some ([.attractionSetup, .attractionCalculation], .pairChannel) ∧
      argument.stepRule? .deriveLowerPairedState =
        some ([.groundSetup, .groundCalculation], .lowerPairedState) ∧
      argument.stepRule? .deriveCollectiveCurrentBarrier =
        some ([.persistentSetup, .persistentCalculation], .currentBarrier) ∧
      argument.stepRule? .deriveQualifiedPersistentCurrent =
        some ([.currentBarrier, .rearrangementRarity, .persistentBridge],
          .persistentConclusion) ∧
      argument.stepRule? .deriveGapSolution =
        some ([.gapSetup, .gapCalculation], .gapSolution) ∧
      argument.stepRule? .deriveSubcriticalGap =
        some ([.temperatureSetup, .temperatureCalculation],
          .subcriticalGap) ∧
      argument.stepRule? .deriveTransition =
        some ([.temperatureSetup, .temperatureCalculation], .transition) ∧
      argument.stepRule? .deriveGapLimitingExplanation =
        some ([.gapSetup, .gapCalculation, .gapBridge,
          .temperatureSetup, .temperatureCalculation, .temperatureLimit],
          .limitingExplanation) ∧
      argument.stepRule? .deriveThermoRelations =
        some ([.thermoSetup, .thermoCalculation], .thermoRelations) ∧
      argument.stepRule? .deriveCoherenceResults =
        some ([.coherenceSetup, .coherenceCalculation], .coherenceResults) := by
  native_decide

theorem finite_gap_and_evidence_outputs_consume_required_predecessors :
    argument.stepRule? .deriveFiniteGap =
        some ([.gapSolution, .gapSetup, .gapCalculation, .gapBridge],
          .finiteGap) ∧
      argument.stepRule? .deriveEquilibriumAgreement =
        some ([.thermoRelations, .equilibriumBridge],
          .equilibriumAgreement) ∧
      argument.stepRule? .deriveCoherenceAgreement =
        some ([.coherenceResults, .coherenceBridge],
          .coherenceAgreement) ∧
      argument.stepRule? .deriveResponseResults =
        some ([.responseSetup, .responseCalculation, .meissnerBridge],
          .responseResults) ∧
      argument.stepRule? .retainResponseFormulaPackage =
        some ([.responseResults], .responseFormula) ∧
      argument.stepRule? .derivePenetrationAgreement =
        some ([.responseResults, .penetrationBridge],
          .penetrationAgreement) := by
  decide

theorem limiting_explanation_consumes_family_limit_and_selected_routes :
    zeroTemperatureGapRoute.outputs =
        [.gapSetup, .gapCalculation, .gapBridge, .gapSolution,
          .finiteGap] ∧
      argument.stepRule? .deriveGapLimitingExplanation =
        some ([.gapSetup, .gapCalculation, .gapBridge,
          .temperatureSetup, .temperatureCalculation, .temperatureLimit],
          .limitingExplanation) ∧
      argument.ClaimReliesOnStep
        .limitingExplanation .assembleGapSetup ∧
      argument.ClaimReliesOnStep
        .limitingExplanation .supplyGapCalculation ∧
      argument.ClaimReliesOnStep
        .limitingExplanation .stateGapBridge ∧
      argument.ClaimReliesOnStep
        .limitingExplanation .deriveFiniteGap ∧
      argument.ClaimReliesOnStep
        .limitingExplanation .supplyTemperatureCalculation ∧
      argument.ClaimReliesOnStep
        .limitingExplanation .supplyTemperatureFamilyLimit := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .assembleGroundSetup =
        some ([.pairChannel, .groundLocalSetup], .groundSetup) ∧
      argument.stepRule? .assemblePersistentCurrentSetup =
        some ([.pairChannel, .persistentLocalSetup],
          .persistentSetup) ∧
      argument.stepRule? .assembleGapSetup =
        some ([.lowerPairedState, .gapLocalSetup], .gapSetup) ∧
      argument.stepRule? .assembleTemperatureSetup =
        some ([.finiteGap, .temperatureLocalSetup],
          .temperatureSetup) ∧
      argument.stepRule? .assembleThermoSetup =
        some ([.gapSolution, .transition], .thermoSetup) ∧
      argument.stepRule? .assembleCoherenceSetup =
        some ([.finiteGap, .coherenceLocalSetup], .coherenceSetup) ∧
      argument.stepRule? .assembleResponseSetup =
        some ([.coherenceResults, .responseLocalSetup],
          .responseSetup) := by
  decide

theorem qualified_persistent_current_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .persistentConclusion .authorExpectation := by
  decide

theorem qualified_persistent_current_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .persistentConclusion .interpretiveInference := by
  decide

theorem finite_gap_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .finiteGap .controlledApproximation := by
  decide

theorem meissner_response_retains_physical_bridge :
    argument.ClaimReliesOnJustification
      .responseResults .physicalPrinciple := by
  decide

theorem unresolved_extensions_retain_open_obligation :
    argument.ClaimReliesOnJustification
      .openExtensions .openObligation := by
  decide

end PhysicsLogic.Papers.BardeenCooperSchrieffer1957
