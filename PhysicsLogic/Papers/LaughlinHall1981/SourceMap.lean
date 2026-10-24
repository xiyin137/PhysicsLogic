import PhysicsLogic.Logic.Route

/-!
# Laughlin 1981 Source Map

Auxiliary provenance, epistemic classification, and route order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LaughlinHall1981

open PhysicsLogic.Logic

inductive Atom where
  | loopMobilityGapSetup
  | currentPhaseRigidityCalculation
  | currentPhaseRigidityResult
  | idealHamiltonianSetup
  | idealStateCenterEnergySourceFormula
  | idealFluxTransferCalculation
  | idealFluxTransferResult
  | mobilityGapAdiabaticFollowingCalculation
  | integratedChargeTransferCalculation
  | gaugeReturnIntegerTransferCalculation
  | chargeIndexCorrespondenceCalculation
  | quantizedChargeTransfer
  | currentToConductanceBridge
  | protectedHallQuantizationBridge
  | quantizedHallConductance
  | edgeThermodynamicInputs
  | edgeEquilibrationCalculation
  | edgeAssessment
  | fluxDependenceOpen
  | ringStripSubstitutionOpen
  | tunnelingEffectsOpen
  | thermalActivationProposal
  | resistanceCorrectionCalculation
  | qualifiedErrorAssessment
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | loopSetup
  | currentCalculation
  | currentResult
  | idealSetup
  | idealStateCenterEnergyFormula
  | idealCalculation
  | idealResult
  | followingCalculation
  | transportCalculation
  | indexCalculation
  | correspondenceCalculation
  | quantizedTransfer
  | conductanceBridge
  | protectedBridge
  | quantizedConductance
  | edgeInputs
  | edgeCalculation
  | edgeResult
  | fluxOpen
  | geometryOpen
  | tunnelingOpen
  | thermalProposal
  | correctionCalculation
  | errorResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateLoopSetup
  | calculateCurrentPhaseRigidity
  | deriveCurrentResult
  | stateIdealSetup
  | retainIdealStateCenterEnergySourceFormula
  | calculateIdealFluxTransfer
  | deriveIdealResult
  | calculateAdiabaticFollowing
  | calculateIntegratedTransfer
  | calculateIntegerTransfer
  | calculateChargeCorrespondence
  | deriveQuantizedTransfer
  | supplyConductanceBridge
  | realizeProtectedHallBridge
  | deriveQuantizedConductance
  | stateEdgeInputs
  | calculateEdgeEquilibration
  | deriveEdgeResult
  | retainFluxOpen
  | retainGeometryOpen
  | retainTunnelingOpen
  | stateThermalProposal
  | calculateResistanceCorrection
  | deriveErrorResult
  | deriveCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | currentAndPhaseRigidity
  | idealFluxTransfer
  | dirtyInteractingQuantization
  | edgeEquilibration
  | qualifiedErrors
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | currentFromEnergyAndPhaseCoherence
  | idealGaugeReturnTransfer
  | mobilityGapGaugeQuantization
  | reversibleEdgePump
  | openAndThermalErrorAssessment
  | completeScopedArgument
deriving DecidableEq, Repr

def originalPaper
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. B. Laughlin, Quantized Hall Conductivity in Two Dimensions, Physical Review B 23, 5632-5633 (1981)"
    locator := "journal page " ++ page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .loopSetup .loopMobilityGapSetup .setupPremise
      [originalPaper "5632, Fig. 1"
        "select a two-dimensional ribbon bent into a loop, normal magnetic field, disorder-broadened extended-state bands with localized tails, and a Fermi level in a mobility gap"],
    paperClaim .currentCalculation .currentPhaseRigidityCalculation
      .intermediate
      [originalPaper "5632, eqs. (1)-(2)"
        "identify loop current with the adiabatic flux derivative of total energy; localized states change only by gauge phase and carry no current, while extended states retain phase coherence"],
    paperClaim .currentResult .currentPhaseRigidityResult .mainConclusion
      [originalPaper "5632"
        "retain the energy-derivative current and localized-versus-extended phase-rigidity distinction"
        .normalizedStatement],

    paperClaim .idealSetup .idealHamiltonianSetup .setupPremise
      [originalPaper "5632-5633, eqs. (3)-(7)"
        "select the isotropic effective-mass Hamiltonian, Landau gauge, and ideal noninteracting loop"],
    paperClaim .idealStateCenterEnergyFormula
      .idealStateCenterEnergySourceFormula .intermediate
      [originalPaper "5633, eqs. (7)-(9)"
        "retain the selected center value, its minus Delta A over H_0 shift, the displayed Landau-state energy value, and the resulting linear energy change"],
    paperClaim .idealCalculation .idealFluxTransferCalculation .intermediate
      [originalPaper "5633, eqs. (8)-(11)"
        "use the retained state-center and energy formulas, then apply DeltaPhi = hc/e and one-flux-quantum gauge return, identify integer electron transfer between edges, and obtain I = cneV/DeltaPhi = ne^2 V/h"],
    paperClaim .idealResult .idealFluxTransferResult .mainConclusion
      [originalPaper "5633, eq. (11)"
        "derive the explicit integer Hall-current law and conductance value ne^2/h in the ideal system"],

    paperClaim .followingCalculation .mobilityGapAdiabaticFollowingCalculation
      .intermediate
      [originalPaper "5633, dirty interacting paragraph"
        "use the many-body mobility gap to exclude quasiparticle excitation during slow flux insertion"],
    paperClaim .transportCalculation .integratedChargeTransferCalculation
      .intermediate
      [originalPaper "5633"
        "identify the allowed adiabatic excitation as charge transfer between the two edges"],
    paperClaim .indexCalculation .gaugeReturnIntegerTransferCalculation
      .intermediate
      [originalPaper "5633"
        "exact gauge invariance after one flux quantum restricts the transferred electron number to an integer, which may differ from the ideal value or vanish"],
    paperClaim .correspondenceCalculation .chargeIndexCorrespondenceCalculation
      .intermediate
      [originalPaper "5633, eq. (11)"
        "identify the transferred charge as the integer number of electron-charge units"
        .normalizedStatement],
    paperClaim .quantizedTransfer .quantizedChargeTransfer .mainConclusion
      [originalPaper "5633"
        "establish integer charge transfer for the dirty interacting bulk when the local Fermi level lies everywhere in the mobility gap"
        .normalizedStatement],
    paperClaim .conductanceBridge .currentToConductanceBridge .intermediate
      [originalPaper "5633, eq. (11)"
        "combine the energy/current derivative with integer edge transfer, the edge potential difference, and the explicit ne^2/h coefficient"],
    paperClaim .protectedBridge .protectedHallQuantizationBridge .intermediate
      [originalPaper "5633, dirty interacting paragraph"
        "extend the ideal integer-quantization property through exact gauge return and the many-body mobility gap while allowing a different integer or zero"],
    paperClaim .quantizedConductance .quantizedHallConductance .mainConclusion
      [originalPaper "5633, eq. (11)"
        "conclude that the bulk Hall conductance has the explicit integer value ne^2/h"],

    paperClaim .edgeInputs .edgeThermodynamicInputs .setupPremise
      [originalPaper "5633, edge paragraph"
        "at an edge the effective gap collapses and injected particles thermalize to the local Fermi level"],
    paperClaim .edgeCalculation .edgeEquilibrationCalculation .intermediate
      [originalPaper "5633"
        "argue that isothermal flux differentiation agrees with the adiabatic bulk derivative and that slow flux insertion acts as a reversible edge-to-edge pump"],
    paperClaim .edgeResult .edgeAssessment .mainConclusion
      [originalPaper "5633"
        "conclude that edge effects do not alter the accuracy of the bulk quantization"],

    paperClaim .fluxOpen .fluxDependenceOpen .intermediate
      [originalPaper "5633, final paragraph"
        "list possible flux dependence as remaining to be investigated"],
    paperClaim .geometryOpen .ringStripSubstitutionOpen .intermediate
      [originalPaper "5633, final paragraph"
        "list replacement of the usual strip by the ring geometry as remaining to be investigated"],
    paperClaim .tunnelingOpen .tunnelingEffectsOpen .intermediate
      [originalPaper "5633, final paragraph"
        "list tunneling effects as remaining to be investigated"],
    paperClaim .thermalProposal .thermalActivationProposal .intermediate
      [originalPaper "5633"
        "speculate that thermal activation to the mobility edge is the physically significant error source"],
    paperClaim .correctionCalculation .resistanceCorrectionCalculation
      .intermediate
      [originalPaper "5633, eq. (12)"
        "retain positive ideal and normal resistances, the printed |Delta R_H / R_H| = (R_H / R)^2 correction, and the source's negative measured-Hall-resistance shift"],
    paperClaim .errorResult .qualifiedErrorAssessment .mainConclusion
      [originalPaper "5633"
        "retain the three unresolved effects, the thermal-activation proposal, and the resistance correction without upgrading the speculation"],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "5632-5633"
        "assemble current, ideal, dirty interacting, edge, and qualified error routes"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLoopSetup, premises := [], conclusion := .loopSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .calculateCurrentPhaseRigidity, premises := [],
      conclusion := .currentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCurrentResult,
      premises := [.loopSetup, .currentCalculation],
      conclusion := .currentResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateIdealSetup, premises := [], conclusion := .idealSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .retainIdealStateCenterEnergySourceFormula, premises := [],
      conclusion := .idealStateCenterEnergyFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateIdealFluxTransfer, premises := [],
      conclusion := .idealCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIdealResult,
      premises := [.idealSetup, .idealStateCenterEnergyFormula,
        .idealCalculation],
      conclusion := .idealResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateAdiabaticFollowing, premises := [],
      conclusion := .followingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateIntegratedTransfer,
      premises := [],
      conclusion := .transportCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateIntegerTransfer,
      premises := [],
      conclusion := .indexCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateChargeCorrespondence,
      premises := [],
      conclusion := .correspondenceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveQuantizedTransfer,
      premises := [.loopSetup, .followingCalculation, .transportCalculation,
        .indexCalculation, .correspondenceCalculation],
      conclusion := .quantizedTransfer, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyConductanceBridge,
      premises := [],
      conclusion := .conductanceBridge, inference := .transport,
      justification := .paperDerivation },
    { id := .realizeProtectedHallBridge,
      premises := [.currentResult, .quantizedTransfer, .conductanceBridge],
      conclusion := .protectedBridge, inference := .transport,
      justification := .paperDerivation },
    { id := .deriveQuantizedConductance,
      premises := [.idealSetup, .idealResult, .loopSetup, .protectedBridge],
      conclusion := .quantizedConductance,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEdgeInputs, premises := [], conclusion := .edgeInputs,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .calculateEdgeEquilibration,
      premises := [],
      conclusion := .edgeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEdgeResult,
      premises := [.quantizedConductance, .edgeInputs, .edgeCalculation],
      conclusion := .edgeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .retainFluxOpen, premises := [], conclusion := .fluxOpen,
      inference := .introduce, justification := .openObligation },
    { id := .retainGeometryOpen, premises := [], conclusion := .geometryOpen,
      inference := .introduce, justification := .openObligation },
    { id := .retainTunnelingOpen, premises := [], conclusion := .tunnelingOpen,
      inference := .introduce, justification := .openObligation },
    { id := .stateThermalProposal, premises := [],
      conclusion := .thermalProposal, inference := .introduce,
      justification := .authorExpectation },
    { id := .calculateResistanceCorrection,
      premises := [], conclusion := .correctionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveErrorResult,
      premises := [.fluxOpen, .geometryOpen, .tunnelingOpen,
        .thermalProposal, .correctionCalculation],
      conclusion := .errorResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .deriveCompleteResult,
      premises := [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateLoopSetup => [originalPaper "5632, Fig. 1" "loop and mobility gap"]
  | .calculateCurrentPhaseRigidity =>
      [originalPaper "5632, eqs. (1)-(2)" "current and phase rigidity"]
  | .deriveCurrentResult =>
      [originalPaper "5632" "localized versus extended current result"]
  | .stateIdealSetup =>
      [originalPaper "5632-5633, eqs. (3)-(7)" "ideal Hamiltonian"]
  | .retainIdealStateCenterEnergySourceFormula =>
      [originalPaper "5633, eqs. (7)-(9)"
        "selected state-center, shift, and energy formulas"]
  | .calculateIdealFluxTransfer =>
      [originalPaper "5633, eqs. (8)-(11)" "ideal flux calculation"]
  | .deriveIdealResult =>
      [originalPaper "5633, eq. (11)" "ideal current and conductance law"]
  | .calculateAdiabaticFollowing =>
      [originalPaper "5633" "mobility-gap no-excitation calculation"]
  | .calculateIntegratedTransfer =>
      [originalPaper "5633" "adiabatic charge-transfer excitation"]
  | .calculateIntegerTransfer =>
      [originalPaper "5633" "gauge-return integer transfer"]
  | .calculateChargeCorrespondence =>
      [originalPaper "5633" "electron-unit correspondence"]
  | .deriveQuantizedTransfer =>
      [originalPaper "5633" "dirty interacting integer transfer"]
  | .supplyConductanceBridge =>
      [originalPaper "5633, eq. (11)" "transfer-to-current bridge"]
  | .realizeProtectedHallBridge =>
      [originalPaper "5633" "ideal-to-dirty preservation of integer quantization"]
  | .deriveQuantizedConductance =>
      [originalPaper "5633, eq. (11)" "bulk Hall quantization"]
  | .stateEdgeInputs => [originalPaper "5633" "edge thermalization setup"]
  | .calculateEdgeEquilibration =>
      [originalPaper "5633" "isothermal and adiabatic derivative equivalence"]
  | .deriveEdgeResult =>
      [originalPaper "5633" "edge effects preserve bulk accuracy"]
  | .retainFluxOpen => [originalPaper "5633" "possible flux dependence"]
  | .retainGeometryOpen => [originalPaper "5633" "ring versus strip"]
  | .retainTunnelingOpen => [originalPaper "5633" "tunneling effects"]
  | .stateThermalProposal =>
      [originalPaper "5633" "thermal activation speculation"]
  | .calculateResistanceCorrection =>
      [originalPaper "5633, eq. (12)"
        "absolute fractional Hall-resistance correction and negative sign"]
  | .deriveErrorResult =>
      [originalPaper "5633" "qualified error assessment"]
  | .deriveCompleteResult =>
      [originalPaper "5632-5633" "complete paper argument"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def currentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .currentAndPhaseRigidity,
    kind := .currentFromEnergyAndPhaseCoherence,
    dependsOn := [],
    steps := [.stateLoopSetup, .calculateCurrentPhaseRigidity,
      .deriveCurrentResult],
    outputs := [.loopSetup, .currentResult] }

def idealRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .idealFluxTransfer,
    kind := .idealGaugeReturnTransfer,
    dependsOn := [],
    steps := [.stateIdealSetup, .retainIdealStateCenterEnergySourceFormula,
      .calculateIdealFluxTransfer, .deriveIdealResult],
    outputs := [.idealSetup, .idealStateCenterEnergyFormula, .idealResult] }

def dirtyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dirtyInteractingQuantization,
    kind := .mobilityGapGaugeQuantization,
    dependsOn := [.currentAndPhaseRigidity, .idealFluxTransfer],
    steps := [.calculateAdiabaticFollowing, .calculateIntegratedTransfer,
      .calculateIntegerTransfer, .calculateChargeCorrespondence,
      .deriveQuantizedTransfer, .supplyConductanceBridge,
      .realizeProtectedHallBridge, .deriveQuantizedConductance],
    outputs := [.quantizedTransfer, .protectedBridge,
      .quantizedConductance] }

def edgeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .edgeEquilibration,
    kind := .reversibleEdgePump,
    dependsOn := [.dirtyInteractingQuantization],
    steps := [.stateEdgeInputs, .calculateEdgeEquilibration,
      .deriveEdgeResult],
    outputs := [.edgeResult] }

def errorRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedErrors,
    kind := .openAndThermalErrorAssessment,
    dependsOn := [],
    steps := [.retainFluxOpen, .retainGeometryOpen, .retainTunnelingOpen,
      .stateThermalProposal, .calculateResistanceCorrection,
      .deriveErrorResult],
    outputs := [.errorResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper,
    kind := .completeScopedArgument,
    dependsOn := [.currentAndPhaseRigidity, .idealFluxTransfer,
      .dirtyInteractingQuantization, .edgeEquilibration, .qualifiedErrors],
    steps := [.deriveCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [currentRoute, idealRoute, dirtyRoute, edgeRoute, errorRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Laughlin quantized Hall conductivity (1981)"
    sources := [originalPaper "5632-5633" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .quantizedConductance }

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
    currentRoute.dependsOn = [] ∧
      idealRoute.dependsOn = [] ∧
      dirtyRoute.dependsOn =
        [.currentAndPhaseRigidity, .idealFluxTransfer] ∧
      edgeRoute.dependsOn = [.dirtyInteractingQuantization] ∧
      errorRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.currentAndPhaseRigidity, .idealFluxTransfer,
          .dirtyInteractingQuantization, .edgeEquilibration,
          .qualifiedErrors] := by
  native_decide

theorem independent_input_steps_are_premise_free :
    argument.stepRule? .stateLoopSetup = some ([], .loopSetup) ∧
      argument.stepRule? .stateIdealSetup = some ([], .idealSetup) ∧
      argument.stepRule? .stateEdgeInputs = some ([], .edgeInputs) ∧
      argument.stepRule? .retainFluxOpen = some ([], .fluxOpen) ∧
      argument.stepRule? .retainGeometryOpen = some ([], .geometryOpen) ∧
      argument.stepRule? .retainTunnelingOpen = some ([], .tunnelingOpen) ∧
      argument.stepRule? .stateThermalProposal =
        some ([], .thermalProposal) := by
  native_decide

theorem calculation_and_bridge_contracts_are_premise_free :
    argument.stepRule? .calculateCurrentPhaseRigidity =
        some ([], .currentCalculation) ∧
      argument.stepRule? .retainIdealStateCenterEnergySourceFormula =
        some ([], .idealStateCenterEnergyFormula) ∧
      argument.stepRule? .calculateIdealFluxTransfer =
        some ([], .idealCalculation) ∧
      argument.stepRule? .calculateAdiabaticFollowing =
        some ([], .followingCalculation) ∧
      argument.stepRule? .calculateIntegratedTransfer =
        some ([], .transportCalculation) ∧
      argument.stepRule? .calculateIntegerTransfer =
        some ([], .indexCalculation) ∧
      argument.stepRule? .calculateChargeCorrespondence =
        some ([], .correspondenceCalculation) ∧
      argument.stepRule? .supplyConductanceBridge =
        some ([], .conductanceBridge) ∧
      argument.stepRule? .calculateEdgeEquilibration =
        some ([], .edgeCalculation) ∧
      argument.stepRule? .calculateResistanceCorrection =
        some ([], .correctionCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveCurrentResult =
        some ([.loopSetup, .currentCalculation], .currentResult) ∧
      argument.stepRule? .deriveIdealResult =
        some ([.idealSetup, .idealStateCenterEnergyFormula,
          .idealCalculation], .idealResult) ∧
      argument.stepRule? .deriveQuantizedTransfer =
        some ([.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation],
          .quantizedTransfer) ∧
      argument.stepRule? .realizeProtectedHallBridge =
        some ([.currentResult, .quantizedTransfer, .conductanceBridge],
          .protectedBridge) ∧
      argument.stepRule? .deriveQuantizedConductance =
        some ([.idealSetup, .idealResult, .loopSetup, .protectedBridge],
          .quantizedConductance) ∧
      argument.stepRule? .deriveEdgeResult =
        some ([.quantizedConductance, .edgeInputs, .edgeCalculation],
          .edgeResult) ∧
      argument.stepRule? .deriveErrorResult =
        some ([.fluxOpen, .geometryOpen, .tunnelingOpen,
          .thermalProposal, .correctionCalculation], .errorResult) ∧
      argument.stepRule? .deriveCompleteResult =
        some ([.currentResult, .idealResult, .quantizedTransfer,
          .quantizedConductance, .edgeResult, .errorResult],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveQuantizedTransfer =
        some ([.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation],
          .quantizedTransfer) ∧
      argument.stepRule? .realizeProtectedHallBridge =
        some ([.currentResult, .quantizedTransfer, .conductanceBridge],
          .protectedBridge) ∧
      argument.stepRule? .deriveQuantizedConductance =
        some ([.idealSetup, .idealResult, .loopSetup, .protectedBridge],
          .quantizedConductance) ∧
      argument.stepRule? .deriveEdgeResult =
        some ([.quantizedConductance, .edgeInputs, .edgeCalculation],
          .edgeResult) ∧
      argument.stepRule? .deriveCompleteResult =
        some ([.currentResult, .idealResult, .quantizedTransfer,
          .quantizedConductance, .edgeResult, .errorResult],
          .completeResult) := by
  native_decide

theorem error_result_retains_open_obligations :
    argument.ClaimReliesOnJustification .errorResult .openObligation := by
  decide

theorem error_result_retains_author_expectation :
    argument.ClaimReliesOnJustification .errorResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.LaughlinHall1981
