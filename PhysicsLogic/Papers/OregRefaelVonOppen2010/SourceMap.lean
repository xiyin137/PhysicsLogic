import PhysicsLogic.Logic.Route

/-!
# Oreg-Refael-von Oppen 2010 Source Map

Auxiliary primary-source provenance, paper order, route dependencies, and
epistemic classification for the paper-local semantics in
`PhysicsLogic.Papers.OregRefaelVonOppen2010`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OregRefaelVonOppen2010

open PhysicsLogic.Logic

inductive Atom where
  | uniformWireSetup
  | uniformSpectrumCalculation
  | twoGappedPhases
  | helicalLiquidLocalSetup
  | helicalLiquidSetup
  | helicalTransportCalculation
  | qualifiedHelicalLiquid
  | zeemanInterfaceLocalSetup
  | zeemanInterfaceSetup
  | zeemanInterfaceCalculation
  | zeemanMajoranaMode
  | pairingInterfaceLocalSetup
  | pairingInterfaceSetup
  | pairingInterfaceCalculation
  | pairingMajoranaMode
  | chemicalInterfaceLocalSetup
  | chemicalInterfaceSetup
  | chemicalInterfaceCalculation
  | chemicalMajoranaMode
  | pairingSignLocalSetup
  | pairingSignSetup
  | pairingSignCalculation
  | twoPairingSignModes
  | experimentalLocalSetup
  | experimentalSetup
  | experimentalResponseCalculation
  | vortexExpectation
  | deferredExperimentalScope
  | qualifiedExperimentalAssessment
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | uniformSetup
  | uniformCalculation
  | uniformResult
  | helicalLocalSetup
  | helicalSetup
  | helicalCalculation
  | helicalResult
  | zeemanLocalSetup
  | zeemanSetup
  | zeemanCalculation
  | zeemanResult
  | pairingLocalSetup
  | pairingSetup
  | pairingCalculation
  | pairingResult
  | chemicalLocalSetup
  | chemicalSetup
  | chemicalCalculation
  | chemicalResult
  | signLocalSetup
  | signSetup
  | signCalculation
  | signResult
  | experimentalLocalSetup
  | experimentalSetup
  | experimentalCalculation
  | vortexExpectation
  | experimentalOpenScope
  | experimentalResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateUniformSetup
  | supplyUniformCalculation
  | deriveUniformResult
  | stateHelicalLocalSetup
  | deriveHelicalSetup
  | supplyHelicalCalculation
  | deriveHelicalResult
  | stateZeemanLocalSetup
  | deriveZeemanSetup
  | supplyZeemanCalculation
  | deriveZeemanResult
  | statePairingLocalSetup
  | derivePairingSetup
  | supplyPairingCalculation
  | derivePairingResult
  | stateChemicalLocalSetup
  | deriveChemicalSetup
  | supplyChemicalCalculation
  | deriveChemicalResult
  | stateSignLocalSetup
  | deriveSignSetup
  | supplySignCalculation
  | deriveSignResult
  | stateExperimentalLocalSetup
  | deriveExperimentalSetup
  | supplyExperimentalCalculation
  | stateVortexExpectation
  | retainExperimentalOpenScope
  | deriveExperimentalResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | uniformPhase
  | helicalLiquid
  | zeemanInterface
  | pairingInterface
  | chemicalInterface
  | pairingSign
  | experimentalAssessment
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | homogeneousBulkSpectrum
  | qualifiedHelicalTransport
  | exactZeemanBoundaryMode
  | exactPairingBoundaryMode
  | matchedChemicalBoundaryMode
  | pairingSignBoundaryDoublet
  | qualifiedExperimentalProposal
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Y. Oreg, G. Refael, and F. von Oppen, Helical liquids and Majorana bound states in quantum wires, arXiv:1003.1145v1 (5 March 2010)"
    locator := locator ++ ": " ++ description
    relation := relation }

def texLines
    (range description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("author TeX lines " ++ range) description relation

def equation
    (label description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("author TeX equation " ++ label) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .uniformSetup .uniformWireSetup .setupPremise
      [texLines "46-56"
        "specify wire propagation along y, spin-orbit coupling along z, perpendicular Zeeman field along x, proximity pairing, and spatially uniform parameters"],
    paperClaim .uniformCalculation .uniformSpectrumCalculation .intermediate
      [equation "H0, Eigen, and E0"
        "retain all four Pauli-basis Hamiltonian coefficients, the Bogoliubov-de Gennes spectrum and central-gap formula, and the finite-momentum-gap and transition predicates"
        .reconstructedStep],
    paperClaim .uniformResult .twoGappedPhases .mainConclusion
      [texLines "82-87"
        "distinguish the strict spin-gap and superconducting-gap inequalities across B squared equals Delta squared plus mu squared while the finite-momentum gap remains open"],

    paperClaim .helicalLocalSetup .helicalLiquidLocalSetup .setupPremise
      [texLines "79-80"
        "place the chemical potential inside the Zeeman gap of the uniform wire"],
    paperClaim .helicalSetup .helicalLiquidSetup .intermediate
      [texLines "79-80"
        "combine the selected uniform phase with the chemical-potential window"
        .reconstructedStep],
    paperClaim .helicalCalculation .helicalTransportCalculation .intermediate
      [texLines "79-80"
        "assess opposite spin-momentum structure, weak smooth but nonzero local backscattering, and clean conductance 4e^2/h outside versus 2e^2/h inside the Zeeman gap"
        .reconstructedStep],
    paperClaim .helicalResult .qualifiedHelicalLiquid .mainConclusion
      [texLines "79-80"
        "obtain an effective helical liquid with its 2e^2/h clean plateau and weak smooth backscattering but without strict local-backscattering prohibition"],

    paperClaim .zeemanLocalSetup .zeemanInterfaceLocalSetup .setupPremise
      [texLines "92, 101-106"
        "make the Zeeman field cross the pairing gap and linearize the interface Hamiltonian"],
    paperClaim .zeemanSetup .zeemanInterfaceSetup .intermediate
      [texLines "92, 101-106"
        "combine the uniform phase classification with the selected Zeeman interface"
        .reconstructedStep],
    paperClaim .zeemanCalculation .zeemanInterfaceCalculation .intermediate
      [equation "B, H2B, and sol"
        "retain the ub sigma_y tau_z gradient term, both E_n^2 oscillator branches, the Gaussian envelope, and all coefficients of the self-adjoint zero-mode operator"
        .reconstructedStep],
    paperClaim .zeemanResult .zeemanMajoranaMode .mainConclusion
      [texLines "113-121"
        "the spatially varying Zeeman field has one exact zero-energy oscillator branch, one strictly gapped branch, and a localized self-adjoint Majorana operator"],

    paperClaim .pairingLocalSetup .pairingInterfaceLocalSetup .setupPremise
      [texLines "92, 123-126"
        "make the pairing gap cross the Zeeman field and form the analogous interface"],
    paperClaim .pairingSetup .pairingInterfaceSetup .intermediate
      [texLines "92, 123-126"
        "combine the uniform phase classification with the selected pairing interface"
        .reconstructedStep],
    paperClaim .pairingCalculation .pairingInterfaceCalculation .intermediate
      [equation "H2D"
        "retain the pairing-gradient ud sigma_z tau_y term, distinct from the Zeeman-gradient matrix, and the symmetry-related exact oscillator mode"
        .reconstructedStep],
    paperClaim .pairingResult .pairingMajoranaMode .mainConclusion
      [texLines "123-128"
        "the spatially varying pairing gap supports a self-adjoint Majorana bound state"],

    paperClaim .chemicalLocalSetup .chemicalInterfaceLocalSetup .setupPremise
      [texLines "137-139"
        "join spin-gap and superconducting-gap regions across a chemical-potential step"],
    paperClaim .chemicalSetup .chemicalInterfaceSetup .intermediate
      [texLines "137-139"
        "combine the uniform phase classification with the selected chemical interface"
        .reconstructedStep],
    paperClaim .chemicalCalculation .chemicalInterfaceCalculation .intermediate
      [equation "mu"
        "retain mu_l^2 < B^2-Delta^2 < mu_r^2, both signed decay branches, explicit phase components, and the printed piecewise wavefunction-matching coefficients"
        .reconstructedStep],
    paperClaim .chemicalResult .chemicalMajoranaMode .mainConclusion
      [texLines "137-148"
        "opposite bulk phases and the explicitly matched decaying wavefunctions yield a localized zero-energy self-adjoint Majorana bound state"],

    paperClaim .signLocalSetup .pairingSignLocalSetup .setupPremise
      [texLines "150-161"
        "keep the central sector gapped while changing the sign of the pairing field"],
    paperClaim .signSetup .pairingSignSetup .intermediate
      [texLines "150-161"
        "combine the uniform phase classification with the selected pairing-sign profile"
        .reconstructedStep],
    paperClaim .signCalculation .pairingSignCalculation .intermediate
      [texLines "164"
        "linearize the two finite-momentum sectors, retain exactly two Majorana modes and the squared excitation gap 2u_tilde d, and track weak splitting to energies plus/minus epsilon"
        .reconstructedStep],
    paperClaim .signResult .twoPairingSignModes .mainConclusion
      [texLines "150-164, 169"
        "a pairing-sign zero hosts two Majorana modes, separated from excitations and split by weak coupling"],

    paperClaim .experimentalLocalSetup .experimentalLocalSetup .setupPremise
      [texLines "166-170"
        "propose strong-spin-orbit candidate wires, gate tuning, and a local tunneling probe"],
    paperClaim .experimentalSetup .experimentalSetup .intermediate
      [texLines "166-173"
        "combine chemical-interface and pairing-sign outputs with the proposed materials and probe"
        .reconstructedStep],
    paperClaim .experimentalCalculation .experimentalResponseCalculation
      .intermediate
      [texLines "171-173"
        "calculate the fractional Josephson flux period h/e, contrast it with the conventional h/(2e) period, and retain shot-noise and independent phase proposals"
        .reconstructedStep],
    paperClaim .vortexExpectation .vortexExpectation .intermediate
      [texLines "176"
        "expect a crossing vortex to act nontrivially on the Majorana wavefunctions in a braiding-like manner"],
    paperClaim .experimentalOpenScope .deferredExperimentalScope
      .intermediate
      [texLines "176, 188-190"
        "defer detailed braiding and network consequences and leave material realization and fault-tolerant processing unestablished"],
    paperClaim .experimentalResult .qualifiedExperimentalAssessment
      .mainConclusion
      [texLines "166-176, 188-190"
        "retain calculated response proposals while preserving their expected, deferred, and open scope"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete author manuscript"
        "combine the printed four-term Hamiltonian, conductance plateaus, Zeeman and pairing oscillators, chemical-interface matching, pairing-sign doublet, and doubled Josephson period"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateUniformSetup, premises := [], conclusion := .uniformSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyUniformCalculation, premises := [],
      conclusion := .uniformCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUniformResult,
      premises := [.uniformSetup, .uniformCalculation],
      conclusion := .uniformResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHelicalLocalSetup, premises := [],
      conclusion := .helicalLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveHelicalSetup,
      premises := [.uniformResult, .helicalLocalSetup],
      conclusion := .helicalSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyHelicalCalculation, premises := [],
      conclusion := .helicalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHelicalResult,
      premises := [.helicalSetup, .helicalCalculation],
      conclusion := .helicalResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateZeemanLocalSetup, premises := [],
      conclusion := .zeemanLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveZeemanSetup,
      premises := [.uniformResult, .zeemanLocalSetup],
      conclusion := .zeemanSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyZeemanCalculation, premises := [],
      conclusion := .zeemanCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveZeemanResult,
      premises := [.zeemanSetup, .zeemanCalculation],
      conclusion := .zeemanResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePairingLocalSetup, premises := [],
      conclusion := .pairingLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .derivePairingSetup,
      premises := [.uniformResult, .pairingLocalSetup],
      conclusion := .pairingSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyPairingCalculation, premises := [],
      conclusion := .pairingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePairingResult,
      premises := [.pairingSetup, .pairingCalculation],
      conclusion := .pairingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateChemicalLocalSetup, premises := [],
      conclusion := .chemicalLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveChemicalSetup,
      premises := [.uniformResult, .chemicalLocalSetup],
      conclusion := .chemicalSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyChemicalCalculation, premises := [],
      conclusion := .chemicalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveChemicalResult,
      premises := [.chemicalSetup, .chemicalCalculation],
      conclusion := .chemicalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSignLocalSetup, premises := [],
      conclusion := .signLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveSignSetup,
      premises := [.uniformResult, .signLocalSetup],
      conclusion := .signSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplySignCalculation, premises := [],
      conclusion := .signCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSignResult,
      premises := [.signSetup, .signCalculation],
      conclusion := .signResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateExperimentalLocalSetup, premises := [],
      conclusion := .experimentalLocalSetup, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveExperimentalSetup,
      premises := [.chemicalResult, .signResult,
        .experimentalLocalSetup],
      conclusion := .experimentalSetup, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .supplyExperimentalCalculation, premises := [],
      conclusion := .experimentalCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateVortexExpectation, premises := [],
      conclusion := .vortexExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainExperimentalOpenScope, premises := [],
      conclusion := .experimentalOpenScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveExperimentalResult,
      premises := [.experimentalSetup, .experimentalCalculation,
        .vortexExpectation, .experimentalOpenScope],
      conclusion := .experimentalResult, inference := .logicalComposition,
      justification := .openObligation },

    { id := .assembleCompleteResult,
      premises := [.uniformResult, .helicalResult, .zeemanResult,
        .pairingResult, .chemicalResult, .signResult, .experimentalResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateUniformSetup =>
      [texLines "46-56" "select the homogeneous wire model"]
  | .supplyUniformCalculation =>
      [equation "Eigen and E0" "calculate the bulk spectrum and gaps"
        .reconstructedStep]
  | .deriveUniformResult =>
      [texLines "82-87" "classify the two gapped phases"]
  | .stateHelicalLocalSetup =>
      [texLines "79-80" "place the chemical potential inside the Zeeman gap"]
  | .deriveHelicalSetup =>
      [texLines "79-80"
        "combine the selected uniform phase with the helical local data"
        .reconstructedStep]
  | .supplyHelicalCalculation =>
      [texLines "79-80" "assess spin-momentum locking, scattering, and conductance"
        .reconstructedStep]
  | .deriveHelicalResult =>
      [texLines "79-80" "retain the qualified helical-liquid conclusion"]
  | .stateZeemanLocalSetup =>
      [texLines "101-106" "linearize the Zeeman-field crossing"]
  | .deriveZeemanSetup =>
      [texLines "92, 101-106"
        "combine the selected uniform phase with the Zeeman interface data"
        .reconstructedStep]
  | .supplyZeemanCalculation =>
      [equation "B, H2B, and sol" "solve the exact Zeeman-interface mode"
        .reconstructedStep]
  | .deriveZeemanResult =>
      [texLines "113-121" "identify the gapped self-adjoint zero mode"]
  | .statePairingLocalSetup =>
      [texLines "123-126" "form the pairing-gap crossing"]
  | .derivePairingSetup =>
      [texLines "92, 123-126"
        "combine the selected uniform phase with the pairing interface data"
        .reconstructedStep]
  | .supplyPairingCalculation =>
      [equation "H2D" "transfer the squared-Hamiltonian solution by symmetry"
        .reconstructedStep]
  | .derivePairingResult =>
      [texLines "128" "identify the self-adjoint pairing-interface mode"]
  | .stateChemicalLocalSetup =>
      [texLines "137-139" "form the chemical-potential phase interface"]
  | .deriveChemicalSetup =>
      [texLines "137-139"
        "combine the selected uniform phase with the chemical interface data"
        .reconstructedStep]
  | .supplyChemicalCalculation =>
      [equation "mu" "match the decaying boundary solutions"
        .reconstructedStep]
  | .deriveChemicalResult =>
      [texLines "139-148" "identify the matched Majorana bound state"]
  | .stateSignLocalSetup =>
      [texLines "150-161" "change the pairing sign with the central gap open"]
  | .deriveSignSetup =>
      [texLines "150-161"
        "combine the selected uniform phase with the pairing-sign data"
        .reconstructedStep]
  | .supplySignCalculation =>
      [texLines "164" "solve the two finite-momentum zero modes"
        .reconstructedStep]
  | .deriveSignResult =>
      [texLines "164, 169" "retain two modes and weak-coupling splitting"]
  | .stateExperimentalLocalSetup =>
      [texLines "166-170" "propose materials, gate tuning, and local probing"]
  | .deriveExperimentalSetup =>
      [texLines "166-173"
        "combine boundary-mode outputs with materials and probe data"
        .reconstructedStep]
  | .supplyExperimentalCalculation =>
      [texLines "171-173" "calculate response periods and phase manipulation"
        .reconstructedStep]
  | .stateVortexExpectation =>
      [texLines "176" "state the expected vortex effect"]
  | .retainExperimentalOpenScope =>
      [texLines "176, 188-190" "preserve deferred and unestablished claims"]
  | .deriveExperimentalResult =>
      [texLines "166-176, 188-190" "assemble the qualified proposal"]
  | .assembleCompleteResult =>
      [originalPaper "complete author manuscript"
        "assemble all seven substantive routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def uniformPhaseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .uniformPhase, kind := .homogeneousBulkSpectrum,
    dependsOn := [],
    steps := [.stateUniformSetup, .supplyUniformCalculation,
      .deriveUniformResult],
    outputs := [.uniformResult] }

def helicalLiquidRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .helicalLiquid, kind := .qualifiedHelicalTransport,
    dependsOn := [.uniformPhase],
    steps := [.stateHelicalLocalSetup, .deriveHelicalSetup,
      .supplyHelicalCalculation, .deriveHelicalResult],
    outputs := [.helicalResult] }

def zeemanInterfaceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .zeemanInterface, kind := .exactZeemanBoundaryMode,
    dependsOn := [.uniformPhase],
    steps := [.stateZeemanLocalSetup, .deriveZeemanSetup,
      .supplyZeemanCalculation, .deriveZeemanResult],
    outputs := [.zeemanResult] }

def pairingInterfaceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pairingInterface, kind := .exactPairingBoundaryMode,
    dependsOn := [.uniformPhase],
    steps := [.statePairingLocalSetup, .derivePairingSetup,
      .supplyPairingCalculation, .derivePairingResult],
    outputs := [.pairingResult] }

def chemicalInterfaceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chemicalInterface, kind := .matchedChemicalBoundaryMode,
    dependsOn := [.uniformPhase],
    steps := [.stateChemicalLocalSetup, .deriveChemicalSetup,
      .supplyChemicalCalculation, .deriveChemicalResult],
    outputs := [.chemicalResult] }

def pairingSignRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pairingSign, kind := .pairingSignBoundaryDoublet,
    dependsOn := [.uniformPhase],
    steps := [.stateSignLocalSetup, .deriveSignSetup,
      .supplySignCalculation, .deriveSignResult],
    outputs := [.signResult] }

def experimentalAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .experimentalAssessment, kind := .qualifiedExperimentalProposal,
    dependsOn := [.chemicalInterface, .pairingSign],
    steps := [.stateExperimentalLocalSetup, .deriveExperimentalSetup,
      .supplyExperimentalCalculation, .stateVortexExpectation,
      .retainExperimentalOpenScope, .deriveExperimentalResult],
    outputs := [.experimentalResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.uniformPhase, .helicalLiquid, .zeemanInterface,
      .pairingInterface, .chemicalInterface, .pairingSign,
      .experimentalAssessment],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [uniformPhaseRoute, helicalLiquidRoute, zeemanInterfaceRoute,
    pairingInterfaceRoute, chemicalInterfaceRoute, pairingSignRoute,
    experimentalAssessmentRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Oreg-Refael-von Oppen helical liquids and Majorana bound states"
    sources :=
      [originalPaper "complete arXiv v1 PDF and author TeX"
        "original manuscript archived with stable PDF and source"]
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
    uniformPhaseRoute.dependsOn = [] ∧
      helicalLiquidRoute.dependsOn = [.uniformPhase] ∧
      zeemanInterfaceRoute.dependsOn = [.uniformPhase] ∧
      pairingInterfaceRoute.dependsOn = [.uniformPhase] ∧
      chemicalInterfaceRoute.dependsOn = [.uniformPhase] ∧
      pairingSignRoute.dependsOn = [.uniformPhase] ∧
      experimentalAssessmentRoute.dependsOn =
        [.chemicalInterface, .pairingSign] ∧
      completeRoute.dependsOn =
        [.uniformPhase, .helicalLiquid, .zeemanInterface,
          .pairingInterface, .chemicalInterface, .pairingSign,
          .experimentalAssessment] := by
  native_decide

theorem early_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .stateUniformSetup =
        some ([], .uniformSetup) ∧
      argument.stepRule? .supplyUniformCalculation =
        some ([], .uniformCalculation) ∧
      argument.stepRule? .stateHelicalLocalSetup =
        some ([], .helicalLocalSetup) ∧
      argument.stepRule? .supplyHelicalCalculation =
        some ([], .helicalCalculation) ∧
      argument.stepRule? .stateZeemanLocalSetup =
        some ([], .zeemanLocalSetup) ∧
      argument.stepRule? .supplyZeemanCalculation =
        some ([], .zeemanCalculation) ∧
      argument.stepRule? .statePairingLocalSetup =
        some ([], .pairingLocalSetup) ∧
      argument.stepRule? .supplyPairingCalculation =
        some ([], .pairingCalculation) ∧
      argument.stepRule? .stateChemicalLocalSetup =
        some ([], .chemicalLocalSetup) ∧
      argument.stepRule? .supplyChemicalCalculation =
        some ([], .chemicalCalculation) := by
  native_decide

theorem late_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .stateSignLocalSetup =
        some ([], .signLocalSetup) ∧
      argument.stepRule? .supplySignCalculation =
        some ([], .signCalculation) ∧
      argument.stepRule? .stateExperimentalLocalSetup =
        some ([], .experimentalLocalSetup) ∧
      argument.stepRule? .supplyExperimentalCalculation =
        some ([], .experimentalCalculation) ∧
      argument.stepRule? .stateVortexExpectation =
        some ([], .vortexExpectation) ∧
      argument.stepRule? .retainExperimentalOpenScope =
        some ([], .experimentalOpenScope) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveUniformResult =
        some ([.uniformSetup, .uniformCalculation], .uniformResult) ∧
      argument.stepRule? .deriveHelicalSetup =
        some ([.uniformResult, .helicalLocalSetup], .helicalSetup) ∧
      argument.stepRule? .deriveHelicalResult =
        some ([.helicalSetup, .helicalCalculation], .helicalResult) ∧
      argument.stepRule? .deriveZeemanSetup =
        some ([.uniformResult, .zeemanLocalSetup], .zeemanSetup) ∧
      argument.stepRule? .deriveZeemanResult =
        some ([.zeemanSetup, .zeemanCalculation], .zeemanResult) ∧
      argument.stepRule? .derivePairingSetup =
        some ([.uniformResult, .pairingLocalSetup], .pairingSetup) ∧
      argument.stepRule? .derivePairingResult =
        some ([.pairingSetup, .pairingCalculation], .pairingResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveChemicalSetup =
        some ([.uniformResult, .chemicalLocalSetup], .chemicalSetup) ∧
      argument.stepRule? .deriveChemicalResult =
        some ([.chemicalSetup, .chemicalCalculation], .chemicalResult) ∧
      argument.stepRule? .deriveSignSetup =
        some ([.uniformResult, .signLocalSetup], .signSetup) ∧
      argument.stepRule? .deriveSignResult =
        some ([.signSetup, .signCalculation], .signResult) ∧
      argument.stepRule? .deriveExperimentalSetup =
        some ([.chemicalResult, .signResult, .experimentalLocalSetup],
          .experimentalSetup) ∧
      argument.stepRule? .deriveExperimentalResult =
        some ([.experimentalSetup, .experimentalCalculation,
          .vortexExpectation, .experimentalOpenScope],
          .experimentalResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.uniformResult, .helicalResult, .zeemanResult,
          .pairingResult, .chemicalResult, .signResult,
          .experimentalResult], .completeResult) := by
  native_decide

theorem helical_result_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .helicalResult .controlledApproximation := by
  native_decide

theorem experimental_result_retains_author_expectation_status :
    argument.ClaimReliesOnJustification
      .experimentalResult .authorExpectation := by
  native_decide

theorem experimental_result_retains_open_scope :
    argument.ClaimReliesOnJustification
      .experimentalResult .openObligation := by
  native_decide

end PhysicsLogic.Papers.OregRefaelVonOppen2010
