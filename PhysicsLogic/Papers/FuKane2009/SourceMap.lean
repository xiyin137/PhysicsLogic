import PhysicsLogic.Logic.Route

/-!
# Fu-Kane 2009 Source Map

Auxiliary provenance and route order for the primary semantic formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FuKane2009

open PhysicsLogic.Logic

inductive Atom where
  | majoranaInterfaceSetup
  | majoranaBulkPhaseCalculation
  | majoranaBulkGapSourceFormula
  | importedSSHZeroModeCalculation
  | bdgZeroModeSelfConjugacyIdentification
  | establishedMajoranaInterface
  | junctionSetup
  | andreevSpectrumCalculation
  | establishedJunctionSpectrum
  | parityAnomalyCalculation
  | establishedParityAnomaly
  | fractionalResponseSetup
  | josephsonCurrentCalculation
  | establishedFractionalResponse
  | switchingNoiseSetup
  | switchingRateCalculation
  | telegraphNoiseCalculation
  | experimentalScope
  | establishedSwitchingNoise
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | majoranaSetup
  | majoranaBulkCalculation
  | majoranaBulkFormula
  | majoranaZeroModeCalculation
  | majoranaSelfConjugacyIdentification
  | majoranaResult
  | junctionSetup
  | spectrumCalculation
  | spectrumResult
  | parityCalculation
  | parityResult
  | fractionalSetup
  | currentCalculation
  | fractionalResult
  | switchingSetup
  | rateCalculation
  | noiseCalculation
  | experimentalScope
  | switchingResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMajoranaInterfaceSetup
  | calculateMajoranaBulkPhases
  | retainMajoranaBulkSourceFormula
  | importSSHZeroMode
  | identifyMajoranaSelfConjugacy
  | deriveMajoranaInterface
  | stateJunctionSetup
  | calculateAndreevSpectrum
  | deriveJunctionSpectrum
  | calculateParityAnomaly
  | deriveParityAnomaly
  | selectFractionalResponseRegime
  | calculateJosephsonCurrent
  | deriveFractionalResponse
  | stateSwitchingNoiseSetup
  | calculateSwitchingRate
  | calculateTelegraphNoise
  | retainExperimentalScope
  | deriveSwitchingNoise
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | boundaryMajorana
  | junctionSpectrum
  | parityAnomaly
  | fractionalJosephsonResponse
  | paritySwitchingNoise
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | superconductingMagneticInterfaceMajorana
  | qshiJunctionSpectrum
  | localBulkParityAccounting
  | parityResolvedJosephsonResponse
  | finiteTemperatureSwitchingNoise
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Liang Fu and C. L. Kane, Josephson Current and Noise at a Superconductor-Quantum Spin Hall Insulator-Superconductor Junction, arXiv:0804.4469v1; Physical Review B 79, 161408(R) (2009)"
    locator := locator ++ ": " ++ description
    relation := relation }

def paperPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("page " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .majoranaSetup .majoranaInterfaceSetup .setupPremise
      [paperPage "2, discussion after eq. (3)"
        "select the helical QSHI edge, superconducting-gap and magnetic-gap regions, and their physical interface"],
    paperClaim .majoranaBulkCalculation .majoranaBulkPhaseCalculation
      .intermediate
      [paperPage "2, discussion after eq. (3)"
        "use M greater than mu for the magnetic gap, calculate the smaller of |Delta_0 plus or minus M|, locate the single-band closing, and reduce the near-transition sector to a sign-changing SSH mass"
        .reconstructedStep],
    paperClaim .majoranaBulkFormula .majoranaBulkGapSourceFormula
      .intermediate
      [paperPage "2, discussion after eq. (3)"
        "retain M greater than mu and the printed min(|Delta_0 + M|, |Delta_0 - M|) scalar gap formula whose equality surface forces zero selected gap"],
    paperClaim .majoranaZeroModeCalculation .importedSSHZeroModeCalculation
      .intermediate
      [paperPage "2, discussion after eq. (3)"
        "invoke the known SSH zero-mode result at the sign-changing interface to obtain a localized zero-energy bound state"],
    paperClaim .majoranaSelfConjugacyIdentification
      .bdgZeroModeSelfConjugacyIdentification .intermediate
      [paperPage "2, discussion before and after eq. (3)"
        "combine Gamma_{-E} = Gamma_E^dagger with E = 0 to identify the bound-state operator as self-conjugate"
        .reconstructedStep],
    paperClaim .majoranaResult .establishedMajoranaInterface .mainConclusion
      [paperPage "2, discussion after eq. (3)"
        "establish a localized zero-energy Majorana mode at the superconducting-magnetic interface"
        .reconstructedStep],

    paperClaim .junctionSetup .junctionSetup .setupPremise
      [paperPage "1-2, eqs. (1)-(3)"
        "select a QSHI helical edge, proximity-induced s-wave pairing, and the S-QSHI-S Bogoliubov-de Gennes junction"],
    paperClaim .spectrumCalculation .andreevSpectrumCalculation .intermediate
      [paperPage "2, eqs. (4)-(5) and Fig. 2"
        "calculate kappa^2=M_0^2-mu^2, D=1/[1+(M_0 sinh(kappa L)/kappa)^2], epsilon_0(phi)=sqrt(D) Delta_0 cos(phi/2), the particle-hole partner, and H=epsilon_0(phi)(N_0-1/2) for N_0=0,1"
        .reconstructedStep],
    paperClaim .spectrumResult .establishedJunctionSpectrum .mainConclusion
      [paperPage "2, after eq. (5)"
        "establish the parity-resolved occupation Hamiltonian, the transparent and magnetic-barrier transmission branches, and the exact zero-energy crossing at phi=pi"
        .reconstructedStep],

    paperClaim .parityCalculation .parityAnomalyCalculation .intermediate
      [paperPage "2-3, after eq. (5)"
        "use local fermion-parity conservation to protect the crossing, track one crossing under a 2pi advance, and resolve the apparent local parity change by bulk QSHI parity transfer"
        .reconstructedStep],
    paperClaim .parityResult .establishedParityAnomaly .mainConclusion
      [paperPage "3, parity-anomaly discussion"
        "establish the local parity anomaly together with globally conserved parity and physically distinct flux sectors"],

    paperClaim .fractionalSetup .fractionalResponseSetup .setupPremise
      [paperPage "3, paragraph before eq. (6)"
        "select the near-degeneracy, low-temperature, short-junction single-level regime"],
    paperClaim .currentCalculation .josephsonCurrentCalculation .intermediate
      [paperPage "3, eq. (6)"
        "calculate I_0(phi)=(1/2)sqrt(D)e Delta_0 sin(phi/2), I_+=I_0, and I_-=-I_0; absent parity-changing transitions retain the selected four-pi current branch"
        .reconstructedStep],
    paperClaim .fractionalResult .establishedFractionalResponse .mainConclusion
      [paperPage "1 and 3, abstract and after eq. (6)"
        "obtain a fixed-parity current that is 4pi rather than 2pi periodic and interpret it as the fractional Josephson effect"],

    paperClaim .switchingSetup .switchingNoiseSetup .setupPremise
      [paperPage "3, after eq. (6)"
        "allow finite-temperature inelastic parity-changing processes when an external fermion is available"],
    paperClaim .rateCalculation .switchingRateCalculation .intermediate
      [paperPage "3, eqs. (8)-(11)"
        "calculate the separate eq. (9) upward/downward rates and detailed balance; impose w_1=w_2 only on the symmetric branch; retain eq. (11) quasiparticle exp(-Delta_0/T) versus two-dimensional hopping exp(-(T_0/T)^(1/3)) activation"
        .reconstructedStep],
    paperClaim .noiseCalculation .telegraphNoiseCalculation .intermediate
      [paperPage "3-4, eqs. (7), (12), and (13)"
        "derive the two-pi equilibrium current I_0 tanh(epsilon_0/(2T)), tau^-1=4w cosh^2(epsilon_0/(2T)), Lorentzian S(omega)=4I_0^2 tau/[cosh^2(epsilon_0/(2T))(1+omega^2 tau^2)], and S(0)=I_0^2/[w cosh^4(epsilon_0/(2T))]"
        .reconstructedStep],
    paperClaim .experimentalScope .experimentalScope .intermediate
      [paperPage "4, final paragraphs"
        "retain HgCdTe junction dimensions and current scales as an experimental proposal rather than an established observation"],
    paperClaim .switchingResult .establishedSwitchingNoise .mainConclusion
      [paperPage "1 and 3-4"
        "combine positive-temperature switching, separately activated bath mechanisms, the printed Lorentzian and derived zero-frequency limit, thermal two-pi versus protected four-pi currents, and open experimental status"
        .reconstructedStep],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete v1 author manuscript"
        "assemble the junction spectrum, parity anomaly, fractional response, switching-noise calculation, and experimental scope"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMajoranaInterfaceSetup, premises := [],
      conclusion := .majoranaSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .calculateMajoranaBulkPhases, premises := [],
      conclusion := .majoranaBulkCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .retainMajoranaBulkSourceFormula,
      premises := [.majoranaSetup, .majoranaBulkCalculation],
      conclusion := .majoranaBulkFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .importSSHZeroMode,
      premises := [],
      conclusion := .majoranaZeroModeCalculation,
      inference := .computation, justification := .importedResult },
    { id := .identifyMajoranaSelfConjugacy,
      premises := [],
      conclusion := .majoranaSelfConjugacyIdentification,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveMajoranaInterface,
      premises := [.majoranaSetup, .majoranaBulkCalculation,
        .majoranaBulkFormula, .majoranaZeroModeCalculation,
        .majoranaSelfConjugacyIdentification],
      conclusion := .majoranaResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateJunctionSetup, premises := [],
      conclusion := .junctionSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateAndreevSpectrum, premises := [],
      conclusion := .spectrumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveJunctionSpectrum,
      premises := [.junctionSetup, .spectrumCalculation],
      conclusion := .spectrumResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateParityAnomaly, premises := [],
      conclusion := .parityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveParityAnomaly,
      premises := [.spectrumResult, .parityCalculation],
      conclusion := .parityResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .selectFractionalResponseRegime, premises := [.parityResult],
      conclusion := .fractionalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateJosephsonCurrent, premises := [],
      conclusion := .currentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFractionalResponse,
      premises := [.fractionalSetup, .currentCalculation],
      conclusion := .fractionalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSwitchingNoiseSetup, premises := [.fractionalResult],
      conclusion := .switchingSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateSwitchingRate, premises := [],
      conclusion := .rateCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateTelegraphNoise,
      premises := [],
      conclusion := .noiseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainExperimentalScope, premises := [],
      conclusion := .experimentalScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveSwitchingNoise,
      premises := [.switchingSetup, .rateCalculation, .noiseCalculation,
        .experimentalScope],
      conclusion := .switchingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleCompleteResult,
      premises := [.majoranaResult, .spectrumResult, .parityResult,
        .fractionalResult, .switchingResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateMajoranaInterfaceSetup =>
      [paperPage "2, after eq. (3)"
        "state the superconducting-gap and magnetic-gap interface setup"]
  | .calculateMajoranaBulkPhases =>
      [paperPage "2, after eq. (3)"
        "apply M greater than mu, the combined-gap formula, the equality closing, and the near-critical SSH reduction"]
  | .retainMajoranaBulkSourceFormula =>
      [paperPage "2, after eq. (3)"
        "retain the selected M greater than mu inequality, printed combined-gap minimum, and checked equality closing"]
  | .importSSHZeroMode =>
      [paperPage "2, after eq. (3)"
        "use the known SSH sign-changing-mass zero mode and the cited Fu-Kane result"]
  | .identifyMajoranaSelfConjugacy =>
      [paperPage "2, before and after eq. (3)"
        "specialize the particle-hole operator relation to the zero-energy bound state"
        .reconstructedStep]
  | .deriveMajoranaInterface =>
      [paperPage "2, after eq. (3)"
        "identify the localized zero-energy self-conjugate mode"
        .reconstructedStep]
  | .stateJunctionSetup =>
      [paperPage "1-2, eqs. (1)-(3)"
        "state the QSHI edge and superconducting-junction setup"]
  | .calculateAndreevSpectrum =>
      [paperPage "2, eqs. (4)-(5)" "calculate the parity-resolved spectrum"]
  | .deriveJunctionSpectrum =>
      [paperPage "2" "assemble the low-energy junction result"
        .reconstructedStep]
  | .calculateParityAnomaly =>
      [paperPage "2-3" "calculate local parity protection and bulk transfer"]
  | .deriveParityAnomaly =>
      [paperPage "3" "interpret the apparent local parity change as an anomaly"]
  | .selectFractionalResponseRegime =>
      [paperPage "3" "select the low-temperature short-junction regime"]
  | .calculateJosephsonCurrent =>
      [paperPage "3, eq. (6)" "calculate the two current branches"]
  | .deriveFractionalResponse =>
      [paperPage "3" "derive the fractional Josephson response"]
  | .stateSwitchingNoiseSetup =>
      [paperPage "3" "introduce finite-temperature parity-changing processes"]
  | .calculateSwitchingRate =>
      [paperPage "3, eqs. (8)-(11)" "calculate the switching rate"]
  | .calculateTelegraphNoise =>
      [paperPage "3-4, eqs. (7), (12), and (13)"
        "calculate equilibration and the telegraph-noise spectrum"]
  | .retainExperimentalScope =>
      [paperPage "4" "retain the HgCdTe realization as proposed"]
  | .deriveSwitchingNoise =>
      [paperPage "3-4" "assemble the switching-noise prediction"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "complete v1 author manuscript"
        "assemble all scoped routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def boundaryMajoranaRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryMajorana,
    kind := .superconductingMagneticInterfaceMajorana,
    dependsOn := [],
    steps := [.stateMajoranaInterfaceSetup,
      .calculateMajoranaBulkPhases, .retainMajoranaBulkSourceFormula,
      .importSSHZeroMode,
      .identifyMajoranaSelfConjugacy, .deriveMajoranaInterface],
    outputs := [.majoranaSetup, .majoranaBulkCalculation,
      .majoranaBulkFormula, .majoranaZeroModeCalculation,
      .majoranaSelfConjugacyIdentification,
      .majoranaResult] }

def junctionSpectrumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .junctionSpectrum, kind := .qshiJunctionSpectrum,
    dependsOn := [],
    steps := [.stateJunctionSetup, .calculateAndreevSpectrum,
      .deriveJunctionSpectrum],
    outputs := [.junctionSetup, .spectrumCalculation, .spectrumResult] }

def parityAnomalyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parityAnomaly, kind := .localBulkParityAccounting,
    dependsOn := [.junctionSpectrum],
    steps := [.calculateParityAnomaly, .deriveParityAnomaly],
    outputs := [.parityCalculation, .parityResult] }

def fractionalResponseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fractionalJosephsonResponse,
    kind := .parityResolvedJosephsonResponse,
    dependsOn := [.parityAnomaly],
    steps := [.selectFractionalResponseRegime,
      .calculateJosephsonCurrent, .deriveFractionalResponse],
    outputs := [.fractionalSetup, .currentCalculation, .fractionalResult] }

def switchingNoiseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .paritySwitchingNoise,
    kind := .finiteTemperatureSwitchingNoise,
    dependsOn := [.fractionalJosephsonResponse],
    steps := [.stateSwitchingNoiseSetup, .calculateSwitchingRate,
      .calculateTelegraphNoise, .retainExperimentalScope,
      .deriveSwitchingNoise],
    outputs := [.switchingSetup, .rateCalculation, .noiseCalculation,
      .experimentalScope, .switchingResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.boundaryMajorana, .junctionSpectrum, .parityAnomaly,
      .fractionalJosephsonResponse, .paritySwitchingNoise],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [boundaryMajoranaRoute, junctionSpectrumRoute, parityAnomalyRoute,
    fractionalResponseRoute, switchingNoiseRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Fu-Kane fractional Josephson effect (2009)"
    sources :=
      [originalPaper "complete v1 author manuscript"
        "original arXiv manuscript and published Physical Review B article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    boundaryMajoranaRoute.dependsOn = [] ∧
      junctionSpectrumRoute.dependsOn = [] ∧
      parityAnomalyRoute.dependsOn = [.junctionSpectrum] ∧
      fractionalResponseRoute.dependsOn = [.parityAnomaly] ∧
      switchingNoiseRoute.dependsOn = [.fractionalJosephsonResponse] ∧
      completeRoute.dependsOn =
        [.boundaryMajorana, .junctionSpectrum, .parityAnomaly,
          .fractionalJosephsonResponse, .paritySwitchingNoise] := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateMajoranaBulkPhases =
        some ([], .majoranaBulkCalculation) ∧
      argument.stepRule? .importSSHZeroMode =
        some ([], .majoranaZeroModeCalculation) ∧
      argument.stepRule? .identifyMajoranaSelfConjugacy =
        some ([], .majoranaSelfConjugacyIdentification) ∧
      argument.stepRule? .calculateAndreevSpectrum =
        some ([], .spectrumCalculation) ∧
      argument.stepRule? .calculateParityAnomaly =
        some ([], .parityCalculation) ∧
      argument.stepRule? .calculateJosephsonCurrent =
        some ([], .currentCalculation) ∧
      argument.stepRule? .calculateSwitchingRate =
        some ([], .rateCalculation) ∧
      argument.stepRule? .calculateTelegraphNoise =
        some ([], .noiseCalculation) := by
  decide

theorem dependent_setups_apply_inherited_results :
    argument.stepRule? .selectFractionalResponseRegime =
        some ([.parityResult], .fractionalSetup) ∧
      argument.stepRule? .stateSwitchingNoiseSetup =
        some ([.fractionalResult], .switchingSetup) := by
  decide

theorem majorana_formula_step_applies_exact_checked_inputs :
    argument.stepRule? .retainMajoranaBulkSourceFormula =
      some ([.majoranaSetup, .majoranaBulkCalculation],
        .majoranaBulkFormula) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveMajoranaInterface =
        some ([.majoranaSetup, .majoranaBulkCalculation,
          .majoranaBulkFormula, .majoranaZeroModeCalculation,
          .majoranaSelfConjugacyIdentification], .majoranaResult) ∧
      argument.stepRule? .deriveJunctionSpectrum =
        some ([.junctionSetup, .spectrumCalculation], .spectrumResult) ∧
      argument.stepRule? .deriveParityAnomaly =
        some ([.spectrumResult, .parityCalculation], .parityResult) ∧
      argument.stepRule? .deriveFractionalResponse =
        some ([.fractionalSetup, .currentCalculation], .fractionalResult) ∧
      argument.stepRule? .deriveSwitchingNoise =
        some ([.switchingSetup, .rateCalculation, .noiseCalculation,
          .experimentalScope], .switchingResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.majoranaResult, .spectrumResult, .parityResult,
          .fractionalResult, .switchingResult], .completeResult) := by
  decide

theorem dependent_routes_consume_checked_outputs :
    argument.ClaimReliesOnStep
        .majoranaResult .retainMajoranaBulkSourceFormula ∧
      argument.ClaimReliesOnStep .parityResult .deriveJunctionSpectrum ∧
      argument.ClaimReliesOnStep
        .fractionalResult .deriveParityAnomaly ∧
      argument.ClaimReliesOnStep
        .switchingResult .deriveFractionalResponse ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveMajoranaInterface ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveJunctionSpectrum ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveParityAnomaly ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFractionalResponse ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSwitchingNoise := by
  decide

theorem majorana_result_retains_imported_ssh_zero_mode_status :
    argument.ClaimReliesOnJustification
      .majoranaResult .importedResult := by
  decide

theorem majorana_self_conjugacy_retains_paper_derivation_status :
    argument.ClaimReliesOnJustification
      .majoranaSelfConjugacyIdentification .paperDerivation := by
  decide

theorem fractional_result_retains_controlled_regime_status :
    argument.ClaimReliesOnJustification
      .fractionalResult .controlledApproximation := by
  decide

theorem parity_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .parityResult .interpretiveInference := by
  decide

theorem switching_result_retains_open_experimental_scope :
    argument.ClaimReliesOnJustification
      .switchingResult .openObligation := by
  decide

end PhysicsLogic.Papers.FuKane2009
