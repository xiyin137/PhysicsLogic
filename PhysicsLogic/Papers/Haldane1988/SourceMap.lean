import PhysicsLogic.Logic.Route

/-!
# Haldane 1988 Source Map

Auxiliary provenance and route order for the primary semantic formalization.
Calculation and selection contracts are source inputs; their physical outputs
are separate claims obtained only by applying the selected premises.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1988

open PhysicsLogic.Logic

inductive Atom where
  | honeycombModelSetup
  | zeroNetFluxChirality
  | fluxBlochCalculation
  | blochHamiltonianOutput
  | bandMassCalculation
  | bandMassOutput
  | establishedHoneycombModel
  | timeReversalReference
  | sameSignRegionSelection
  | sameSignMasses
  | sameSignDeformationCalculation
  | gappedDeformation
  | referenceIndexCalculation
  | referenceZeroIndex
  | trivialIndexTransportCalculation
  | trivialIndexTransport
  | trivialZeroHallPhase
  | anomalousResponseSetup
  | oppositeMassSelection
  | oppositeMassProbe
  | oppositeMassWeakFieldSetup
  | diracLandauCalculation
  | diracLandauLevels
  | zeroModeSpectralFlow
  | spectralFlowCountingCalculation
  | oneLevelDensityShift
  | stredaRelation
  | stredaHallCalculation
  | stredaHallOutput
  | printedOppositeMassStredaFormula
  | anomalousUnitHallPhase
  | phaseDiagramCalculation
  | phaseDiagram
  | criticalFermionCalculation
  | criticalUndoubledFermion
  | continuumAmbiguityCalculation
  | continuumHalfIntegerAmbiguity
  | latticeRestorationCalculation
  | latticeIntegerRestoration
  | parityAnomalyInterpretation
  | spinAndRealizabilityScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | modelSetup
  | zeroFluxChirality
  | blochCalculation
  | blochOutput
  | massCalculation
  | massOutput
  | modelResult
  | referencePhase
  | sameSignSelection
  | sameSign
  | deformationCalculation
  | deformation
  | referenceIndexCalculation
  | referenceZeroIndex
  | transportCalculation
  | transportOutput
  | trivialPhase
  | responseSetup
  | oppositeMassSelection
  | oppositeMassProbe
  | oppositeMassSetup
  | landauCalculation
  | landauOutput
  | spectralFlow
  | countingCalculation
  | densityShift
  | stredaRelation
  | stredaCalculation
  | stredaOutput
  | stredaFormula
  | anomalousPhase
  | phaseDiagramCalculation
  | phaseDiagram
  | criticalCalculation
  | criticalFermion
  | continuumCalculation
  | continuumAmbiguity
  | latticeCalculation
  | latticeRestoration
  | parityInterpretation
  | physicalScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateHoneycombModel
  | stateZeroNetFluxChirality
  | supplyBlochCalculation
  | deriveBlochHamiltonian
  | supplyBandMassCalculation
  | deriveBandMasses
  | assembleModelResult
  | stateTimeReversalReference
  | supplySameSignSelection
  | deriveSameSignMasses
  | supplySameSignDeformationCalculation
  | deriveGappedDeformation
  | supplyReferenceIndexCalculation
  | deriveReferenceZeroIndex
  | supplyTrivialIndexTransportCalculation
  | deriveTrivialIndexTransport
  | deriveTrivialPhase
  | stateAnomalousResponseSetup
  | supplyOppositeMassSelection
  | deriveOppositeMassProbe
  | assembleOppositeMassWeakFieldSetup
  | supplyDiracLandauCalculation
  | deriveDiracLandauLevels
  | extractZeroModeSpectralFlow
  | supplySpectralFlowCountingCalculation
  | deriveOneLevelDensityShift
  | stateStredaRelation
  | supplyStredaHallCalculation
  | deriveStredaHallOutput
  | retainPrintedOppositeMassStredaFormula
  | deriveAnomalousPhase
  | supplyPhaseDiagramCalculation
  | derivePhaseDiagram
  | supplyCriticalFermionCalculation
  | deriveCriticalUndoubledFermion
  | supplyContinuumAmbiguityCalculation
  | deriveContinuumAmbiguity
  | supplyLatticeRestorationCalculation
  | deriveLatticeRestoration
  | assembleParityInterpretation
  | stateSpinAndRealizabilityScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | honeycombBandModel
  | sameSignTrivialPhase
  | oppositeSignAnomalousPhase
  | parityAnomalyInterpretation
  | scopeAndConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | zeroNetFluxBandConstruction
  | gappedReferenceDeformation
  | weakFieldSpectralFlow
  | lowHighEnergyInterpretation
  | validityAndScope
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "F. D. M. Haldane, Model for a Quantum Hall Effect without Landau Levels: Condensed-Matter Realization of the Parity Anomaly, Physical Review Letters 61, 2015-2018 (1988)"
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
    paperClaim .modelSetup .honeycombModelSetup .setupPremise
      [paperPage "2015-2016"
        "select the spinless honeycomb tight-binding model with two sublattices, nearest and second-neighbor hopping, and staggered sublattice energy"],
    paperClaim .zeroFluxChirality .zeroNetFluxChirality .setupPremise
      [paperPage "2015-2016"
        "select periodic local magnetic flux that breaks time reversal while keeping zero total flux through each unit cell"],
    paperClaim .blochCalculation .fluxBlochCalculation .intermediate
      [paperPage "2016, eq. (1)"
        "supply the periodic-vector-potential and phased-hopping Bloch calculation"
        .reconstructedStep],
    paperClaim .blochOutput .blochHamiltonianOutput .intermediate
      [paperPage "2016, eq. (1)"
        "obtain the periodic vector potential, phased hopping, cyclic neighbor geometry, and all four scalar/Pauli coefficients of the printed Bloch Hamiltonian"
        .reconstructedStep],
    paperClaim .massCalculation .bandMassCalculation .intermediate
      [paperPage "2016, eqs. (1)-(3)"
        "supply the band nonoverlap and two-corner-mass calculation"
        .reconstructedStep],
    paperClaim .massOutput .bandMassOutput .intermediate
      [paperPage "2016, eqs. (1)-(3)"
        "obtain band nonoverlap, the two corner Dirac masses, and the gap-closing conditions"
        .reconstructedStep],
    paperClaim .modelResult .establishedHoneycombModel .mainConclusion
      [paperPage "2015-2016"
        "establish a gapped zero-net-flux two-band model with broken time reversal"
        .reconstructedStep],

    paperClaim .referencePhase .timeReversalReference .setupPremise
      [paperPage "2017"
        "use the time-reversal-invariant reference model, for which Hall response vanishes"],
    paperClaim .sameSignSelection .sameSignRegionSelection .setupPremise
      [paperPage "2017"
        "select the mass-parameter region in which the two calculated corner masses have the same sign"],
    paperClaim .sameSign .sameSignMasses .intermediate
      [paperPage "2017"
        "apply the selected same-sign region to the calculated corner masses"
        .reconstructedStep],
    paperClaim .deformationCalculation .sameSignDeformationCalculation
      .intermediate
      [paperPage "2017"
        "supply the selected continuous, gap-preserving deformation argument"
        .reconstructedStep],
    paperClaim .deformation .gappedDeformation .intermediate
      [paperPage "2017"
        "obtain the continuous path from the time-reversal reference while the Fermi level stays in a gap"
        .reconstructedStep],
    paperClaim .referenceIndexCalculation .referenceIndexCalculation
      .intermediate
      [paperPage "2017"
        "supply the time-reversal argument that the reference Hall index vanishes"
        .reconstructedStep],
    paperClaim .referenceZeroIndex .referenceZeroIndex .intermediate
      [paperPage "2017"
        "obtain the zero Hall index of the time-reversal reference"
        .reconstructedStep],
    paperClaim .transportCalculation .trivialIndexTransportCalculation
      .intermediate
      [paperPage "2017"
        "supply Hall-index transport along the selected gapped deformation"
        .reconstructedStep],
    paperClaim .transportOutput .trivialIndexTransport .intermediate
      [paperPage "2017"
        "obtain invariant transport and the same-sign phase index"
        .reconstructedStep],
    paperClaim .trivialPhase .trivialZeroHallPhase .mainConclusion
      [paperPage "2017"
        "same-sign masses have zero Hall coefficient by gapped deformation from the time-reversal reference"],

    paperClaim .responseSetup .anomalousResponseSetup .setupPremise
      [paperPage "2015-2017"
        "select the occupied valence band, Fermi gap, zero-temperature response, and conductance quantum"],
    paperClaim .oppositeMassSelection .oppositeMassSelection .setupPremise
      [paperPage "2016-2017"
        "select the opposite-sign mass region and weak uniform probe field"],
    paperClaim .oppositeMassProbe .oppositeMassProbe .intermediate
      [paperPage "2016-2017"
        "apply the opposite-sign weak-field selection to the calculated masses"
        .reconstructedStep],
    paperClaim .oppositeMassSetup .oppositeMassWeakFieldSetup .intermediate
      [paperPage "2016-2017"
        "assemble the selected zero-field band response with opposite masses and a weak probe field"
        .reconstructedStep],
    paperClaim .landauCalculation .diracLandauCalculation .intermediate
      [paperPage "2016-2017, eqs. (2)-(4)"
        "supply the effective-Dirac and relativistic-Landau-level calculation"
        .reconstructedStep],
    paperClaim .landauOutput .diracLandauLevels .intermediate
      [paperPage "2016-2017, eqs. (2)-(4)"
        "obtain both valley Dirac coefficients and opposite commutators, the printed paired nonzero Landau ladder, and the field-odd valley-signed zero mode"
        .reconstructedStep],
    paperClaim .spectralFlow .zeroModeSpectralFlow .intermediate
      [paperPage "2017"
        "extract the mass-dependent zero-mode spectral flow from the Landau-level output"
        .reconstructedStep],
    paperClaim .countingCalculation .spectralFlowCountingCalculation
      .intermediate
      [paperPage "2017"
        "supply the filled-level counting bridge from opposite masses and zero-mode flow"
        .reconstructedStep],
    paperClaim .densityShift .oneLevelDensityShift .intermediate
      [paperPage "2017"
        "obtain a signed one-level occupation difference, leading particle-number shift nu e B0/h, and leading electric charge-density shift nu e^2 B0/h"
        .reconstructedStep],
    paperClaim .stredaRelation .stredaRelation .setupPremise
      [paperPage "2016, charge-density paragraph"
        "use the printed Streda relation sigma_xy = d rho_charge/d B0 at fixed chemical potential and temperature"],
    paperClaim .stredaCalculation .stredaHallCalculation .intermediate
      [paperPage "2016-2017"
        "supply the calculation from density response and Streda relation to quantized Hall response"
        .reconstructedStep],
    paperClaim .stredaOutput .stredaHallOutput .intermediate
      [paperPage "2016-2017"
        "obtain unit-magnitude integer index, Hall conductance, and index-times-quantum normalization"
        .reconstructedStep],
    paperClaim .stredaFormula .printedOppositeMassStredaFormula
      .intermediate
      [paperPage "2016-2017, eqs. (2), (4), and Streda paragraph"
        "retain the printed corner masses, distinct number and electric charge densities, direct charge-density Streda derivative, Hall index, and conductance normalization"
        .reconstructedStep],
    paperClaim .anomalousPhase .anomalousUnitHallPhase .mainConclusion
      [paperPage "2015 and 2017"
        "opposite-sign masses yield an integer Hall phase with index plus or minus one without net external flux"],
    paperClaim .phaseDiagramCalculation .phaseDiagramCalculation
      .intermediate
      [paperPage "2017, Fig. 2"
        "supply the mass-sign phase-boundary calculation"
        .reconstructedStep],
    paperClaim .phaseDiagram .phaseDiagram .intermediate
      [paperPage "2017, Fig. 2"
        "obtain normal and anomalous phases separated by the two mass-zero critical lines"
        .reconstructedStep],

    paperClaim .criticalCalculation .criticalFermionCalculation
      .intermediate
      [paperPage "2017"
        "supply the interpretation from a mass-zero boundary to the critical low-energy mode"
        .reconstructedStep],
    paperClaim .criticalFermion .criticalUndoubledFermion .intermediate
      [paperPage "2017"
        "obtain a nondegenerate massless chiral fermion on a critical line"
        .reconstructedStep],
    paperClaim .continuumCalculation .continuumAmbiguityCalculation
      .intermediate
      [paperPage "2017"
        "supply the continuum Dirac-sea ambiguity analysis"
        .reconstructedStep],
    paperClaim .continuumAmbiguity .continuumHalfIntegerAmbiguity
      .intermediate
      [paperPage "2017"
        "obtain the unbounded-sea ambiguity and half-integer zero-mode suggestion"
        .reconstructedStep],
    paperClaim .latticeCalculation .latticeRestorationCalculation
      .intermediate
      [paperPage "2017"
        "supply the comparison between continuum ambiguity and full lattice response"
        .reconstructedStep],
    paperClaim .latticeRestoration .latticeIntegerRestoration
      .mainConclusion
      [paperPage "2017"
        "obtain the missing high-energy half and restoration of integral quantum Hall response"
        .reconstructedStep],
    paperClaim .parityInterpretation .parityAnomalyInterpretation
      .mainConclusion
      [paperPage "2017"
        "assemble the critical mode, continuum ambiguity, and lattice completion as the parity-anomaly interpretation"
        .reconstructedStep],
    paperClaim .physicalScope .spinAndRealizabilityScope .intermediate
      [paperPage "2017-2018"
        "record spin doubling, Zeeman gap closure, limited microscopic realizability, magnetic-ordering interpretation, and the time-reversal objection to the proposed domain-wall model"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [paperPage "2015-2018"
        "combine the model, trivial and anomalous phases, phase diagram, parity-anomaly interpretation, and physical scope"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateHoneycombModel, premises := [], conclusion := .modelSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateZeroNetFluxChirality, premises := [],
      conclusion := .zeroFluxChirality, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBlochCalculation, premises := [],
      conclusion := .blochCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBlochHamiltonian,
      premises := [.modelSetup, .zeroFluxChirality, .blochCalculation],
      conclusion := .blochOutput, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyBandMassCalculation, premises := [],
      conclusion := .massCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBandMasses,
      premises := [.blochOutput, .massCalculation],
      conclusion := .massOutput, inference := .computation,
      justification := .paperDerivation },
    { id := .assembleModelResult,
      premises := [.modelSetup, .zeroFluxChirality, .blochOutput,
        .massOutput], conclusion := .modelResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateTimeReversalReference, premises := [],
      conclusion := .referencePhase, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySameSignSelection, premises := [],
      conclusion := .sameSignSelection, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveSameSignMasses,
      premises := [.massOutput, .sameSignSelection],
      conclusion := .sameSign, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplySameSignDeformationCalculation, premises := [],
      conclusion := .deformationCalculation, inference := .deformation,
      justification := .deformationArgument },
    { id := .deriveGappedDeformation,
      premises := [.sameSign, .deformationCalculation],
      conclusion := .deformation, inference := .deformation,
      justification := .deformationArgument },
    { id := .supplyReferenceIndexCalculation, premises := [],
      conclusion := .referenceIndexCalculation, inference := .computation,
      justification := .physicalPrinciple },
    { id := .deriveReferenceZeroIndex,
      premises := [.referencePhase, .referenceIndexCalculation],
      conclusion := .referenceZeroIndex, inference := .computation,
      justification := .physicalPrinciple },
    { id := .supplyTrivialIndexTransportCalculation, premises := [],
      conclusion := .transportCalculation, inference := .deformation,
      justification := .deformationArgument },
    { id := .deriveTrivialIndexTransport,
      premises := [.sameSign, .deformation, .referenceZeroIndex,
        .transportCalculation], conclusion := .transportOutput,
      inference := .deformation, justification := .deformationArgument },
    { id := .deriveTrivialPhase,
      premises := [.referencePhase, .sameSign, .deformation,
        .referenceZeroIndex, .transportOutput],
      conclusion := .trivialPhase, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAnomalousResponseSetup, premises := [],
      conclusion := .responseSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyOppositeMassSelection, premises := [],
      conclusion := .oppositeMassSelection, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveOppositeMassProbe,
      premises := [.massOutput, .oppositeMassSelection],
      conclusion := .oppositeMassProbe, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .assembleOppositeMassWeakFieldSetup,
      premises := [.modelResult, .responseSetup, .oppositeMassProbe],
      conclusion := .oppositeMassSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyDiracLandauCalculation, premises := [],
      conclusion := .landauCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDiracLandauLevels,
      premises := [.oppositeMassSetup, .landauCalculation],
      conclusion := .landauOutput, inference := .computation,
      justification := .paperDerivation },
    { id := .extractZeroModeSpectralFlow,
      premises := [.landauOutput], conclusion := .spectralFlow,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplySpectralFlowCountingCalculation, premises := [],
      conclusion := .countingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOneLevelDensityShift,
      premises := [.oppositeMassSetup, .spectralFlow,
        .countingCalculation], conclusion := .densityShift,
      inference := .computation, justification := .paperDerivation },
    { id := .stateStredaRelation, premises := [],
      conclusion := .stredaRelation, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStredaHallCalculation, premises := [],
      conclusion := .stredaCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStredaHallOutput,
      premises := [.densityShift, .stredaRelation, .stredaCalculation],
      conclusion := .stredaOutput, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedOppositeMassStredaFormula,
      premises := [.densityShift, .stredaRelation, .stredaCalculation],
      conclusion := .stredaFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveAnomalousPhase,
      premises := [.oppositeMassSetup, .landauOutput, .densityShift,
        .stredaRelation, .stredaOutput],
      conclusion := .anomalousPhase, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyPhaseDiagramCalculation, premises := [],
      conclusion := .phaseDiagramCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePhaseDiagram,
      premises := [.massOutput, .phaseDiagramCalculation],
      conclusion := .phaseDiagram, inference := .computation,
      justification := .paperDerivation },

    { id := .supplyCriticalFermionCalculation, premises := [],
      conclusion := .criticalCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveCriticalUndoubledFermion,
      premises := [.phaseDiagram, .criticalCalculation],
      conclusion := .criticalFermion, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyContinuumAmbiguityCalculation, premises := [],
      conclusion := .continuumCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveContinuumAmbiguity,
      premises := [.criticalFermion, .continuumCalculation],
      conclusion := .continuumAmbiguity, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyLatticeRestorationCalculation, premises := [],
      conclusion := .latticeCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveLatticeRestoration,
      premises := [.continuumAmbiguity, .anomalousPhase,
        .latticeCalculation], conclusion := .latticeRestoration,
      inference := .logicalComposition, justification := .interpretiveInference },
    { id := .assembleParityInterpretation,
      premises := [.criticalFermion, .continuumAmbiguity,
        .latticeRestoration], conclusion := .parityInterpretation,
      inference := .logicalComposition, justification := .interpretiveInference },

    { id := .stateSpinAndRealizabilityScope, premises := [],
      conclusion := .physicalScope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.modelResult, .trivialPhase, .anomalousPhase,
        .phaseDiagram, .parityInterpretation, .physicalScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId -> List SourceRef
  | .stateHoneycombModel =>
      [paperPage "2015-2016" "state the spinless honeycomb model"]
  | .stateZeroNetFluxChirality =>
      [paperPage "2015-2016" "state periodic zero-net-flux chirality"]
  | .supplyBlochCalculation =>
      [paperPage "2016, eq. (1)" "supply the phased Bloch calculation"]
  | .deriveBlochHamiltonian =>
      [paperPage "2016, eq. (1)"
        "obtain the cyclic neighbor geometry and all four printed Bloch coefficients"]
  | .supplyBandMassCalculation =>
      [paperPage "2016, eqs. (1)-(3)" "supply the band and mass calculation"]
  | .deriveBandMasses =>
      [paperPage "2016, eqs. (1)-(3)" "apply the band and mass calculation"]
  | .assembleModelResult =>
      [paperPage "2015-2016" "assemble the gapped honeycomb model"
        .reconstructedStep]
  | .stateTimeReversalReference =>
      [paperPage "2017" "state the zero-Hall time-reversal reference"]
  | .supplySameSignSelection =>
      [paperPage "2017" "supply the same-sign mass-region selection"]
  | .deriveSameSignMasses =>
      [paperPage "2017" "apply the same-sign selection to calculated masses"]
  | .supplySameSignDeformationCalculation =>
      [paperPage "2017" "supply the selected gapped deformation argument"]
  | .deriveGappedDeformation =>
      [paperPage "2017" "apply the selected gapped deformation argument"]
  | .supplyReferenceIndexCalculation =>
      [paperPage "2017" "supply the time-reversal zero-index argument"]
  | .deriveReferenceZeroIndex =>
      [paperPage "2017" "obtain the zero reference index"]
  | .supplyTrivialIndexTransportCalculation =>
      [paperPage "2017" "supply the gapped-index transport argument"]
  | .deriveTrivialIndexTransport =>
      [paperPage "2017" "apply the gapped-index transport argument"]
  | .deriveTrivialPhase =>
      [paperPage "2017" "infer zero Hall response in the same-sign phase"]
  | .stateAnomalousResponseSetup =>
      [paperPage "2015-2017" "state occupied-band and response inputs"]
  | .supplyOppositeMassSelection =>
      [paperPage "2016-2017" "supply opposite masses and weak probe field"]
  | .deriveOppositeMassProbe =>
      [paperPage "2016-2017" "apply the opposite-mass probe selection"]
  | .assembleOppositeMassWeakFieldSetup =>
      [paperPage "2016-2017" "assemble the weak-field calculation setup"]
  | .supplyDiracLandauCalculation =>
      [paperPage "2016-2017, eqs. (2)-(4)"
        "supply the two-corner Dirac Landau calculation"]
  | .deriveDiracLandauLevels =>
      [paperPage "2016-2017, eqs. (2)-(4)"
        "obtain valley-signed commutators, the paired printed Landau ladder, and the field-odd unpaired zero mode"]
  | .extractZeroModeSpectralFlow =>
      [paperPage "2017" "extract zero-mode flow at the two corners"]
  | .supplySpectralFlowCountingCalculation =>
      [paperPage "2017" "supply filled-level counting from zero-mode flow"]
  | .deriveOneLevelDensityShift =>
      [paperPage "2017"
        "derive the signed one-level density slope, with leading number shift nu e B0/h and charge shift nu e^2 B0/h"]
  | .stateStredaRelation =>
      [paperPage "2016"
        "state sigma_xy = d rho_charge/d B0 with no extra electron-charge factor"]
  | .supplyStredaHallCalculation =>
      [paperPage "2016-2017" "supply the Streda Hall calculation"]
  | .deriveStredaHallOutput =>
      [paperPage "2016-2017" "apply the Streda Hall calculation"]
  | .retainPrintedOppositeMassStredaFormula =>
      [paperPage "2016-2017, eqs. (2), (4), and Streda paragraph"
        "retain mass signs, distinct number/charge densities, direct charge-density Streda response, and quantized Hall formulas"]
  | .deriveAnomalousPhase =>
      [paperPage "2017" "infer the unit-magnitude integer Hall phase"]
  | .supplyPhaseDiagramCalculation =>
      [paperPage "2017, Fig. 2" "supply the mass-sign phase diagram calculation"]
  | .derivePhaseDiagram =>
      [paperPage "2017, Fig. 2" "apply the mass-sign phase diagram calculation"]
  | .supplyCriticalFermionCalculation =>
      [paperPage "2017" "supply the critical-mode interpretation"]
  | .deriveCriticalUndoubledFermion =>
      [paperPage "2017" "identify the critical undoubled low-energy mode"]
  | .supplyContinuumAmbiguityCalculation =>
      [paperPage "2017" "supply the continuum ambiguity analysis"]
  | .deriveContinuumAmbiguity =>
      [paperPage "2017" "diagnose the continuum half-integer ambiguity"]
  | .supplyLatticeRestorationCalculation =>
      [paperPage "2017" "supply the lattice-completion comparison"]
  | .deriveLatticeRestoration =>
      [paperPage "2017" "restore integrality with high-energy lattice states"]
  | .assembleParityInterpretation =>
      [paperPage "2017" "assemble the parity-anomaly interpretation"
        .reconstructedStep]
  | .stateSpinAndRealizabilityScope =>
      [paperPage "2017-2018" "state spin and realizability limitations"]
  | .assembleCompleteResult =>
      [paperPage "2015-2018" "assemble the complete scoped conclusion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def modelRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .honeycombBandModel, kind := .zeroNetFluxBandConstruction,
    dependsOn := [],
    steps := [.stateHoneycombModel, .stateZeroNetFluxChirality,
      .supplyBlochCalculation, .deriveBlochHamiltonian,
      .supplyBandMassCalculation, .deriveBandMasses,
      .assembleModelResult],
    outputs := [.modelSetup, .zeroFluxChirality, .blochCalculation,
      .blochOutput, .massCalculation, .massOutput, .modelResult] }

def trivialRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sameSignTrivialPhase, kind := .gappedReferenceDeformation,
    dependsOn := [.honeycombBandModel],
    steps := [.stateTimeReversalReference, .supplySameSignSelection,
      .deriveSameSignMasses, .supplySameSignDeformationCalculation,
      .deriveGappedDeformation, .supplyReferenceIndexCalculation,
      .deriveReferenceZeroIndex, .supplyTrivialIndexTransportCalculation,
      .deriveTrivialIndexTransport, .deriveTrivialPhase],
    outputs := [.referencePhase, .sameSignSelection, .sameSign,
      .deformationCalculation, .deformation, .referenceIndexCalculation,
      .referenceZeroIndex, .transportCalculation, .transportOutput,
      .trivialPhase] }

def anomalousRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oppositeSignAnomalousPhase, kind := .weakFieldSpectralFlow,
    dependsOn := [.honeycombBandModel],
    steps := [.stateAnomalousResponseSetup, .supplyOppositeMassSelection,
      .deriveOppositeMassProbe, .assembleOppositeMassWeakFieldSetup,
      .supplyDiracLandauCalculation, .deriveDiracLandauLevels,
      .extractZeroModeSpectralFlow,
      .supplySpectralFlowCountingCalculation, .deriveOneLevelDensityShift,
      .stateStredaRelation, .supplyStredaHallCalculation,
      .deriveStredaHallOutput, .retainPrintedOppositeMassStredaFormula,
      .deriveAnomalousPhase,
      .supplyPhaseDiagramCalculation, .derivePhaseDiagram],
    outputs := [.responseSetup, .oppositeMassSelection,
      .oppositeMassProbe, .oppositeMassSetup, .landauCalculation,
      .landauOutput, .spectralFlow, .countingCalculation, .densityShift,
      .stredaRelation, .stredaCalculation, .stredaOutput,
      .stredaFormula, .anomalousPhase, .phaseDiagramCalculation,
      .phaseDiagram] }

def parityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parityAnomalyInterpretation,
    kind := .lowHighEnergyInterpretation,
    dependsOn := [.oppositeSignAnomalousPhase],
    steps := [.supplyCriticalFermionCalculation,
      .deriveCriticalUndoubledFermion,
      .supplyContinuumAmbiguityCalculation, .deriveContinuumAmbiguity,
      .supplyLatticeRestorationCalculation, .deriveLatticeRestoration,
      .assembleParityInterpretation],
    outputs := [.criticalCalculation, .criticalFermion,
      .continuumCalculation, .continuumAmbiguity, .latticeCalculation,
      .latticeRestoration, .parityInterpretation] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAndConclusion, kind := .validityAndScope,
    dependsOn := [.honeycombBandModel, .sameSignTrivialPhase,
      .oppositeSignAnomalousPhase, .parityAnomalyInterpretation],
    steps := [.stateSpinAndRealizabilityScope, .assembleCompleteResult],
    outputs := [.physicalScope, .completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [modelRoute, trivialRoute, anomalousRoute, parityRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Haldane zero-net-flux integer Hall model (1988)"
    sources :=
      [originalPaper "complete Letter"
        "original Physical Review Letters article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by native_decide

theorem argument_auditable : argument.auditable = true := by native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by native_decide

theorem routes_have_exact_predecessor_graph :
    modelRoute.dependsOn = [] ∧
      trivialRoute.dependsOn = [.honeycombBandModel] ∧
      anomalousRoute.dependsOn = [.honeycombBandModel] ∧
      parityRoute.dependsOn = [.oppositeSignAnomalousPhase] ∧
      scopeRoute.dependsOn = [.honeycombBandModel, .sameSignTrivialPhase,
        .oppositeSignAnomalousPhase, .parityAnomalyInterpretation] := by
  native_decide

-- These setup and calculation contracts are source hypotheses. They become
-- physical conclusions only through the later premise-aware result steps.
theorem early_source_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .stateHoneycombModel = some ([], .modelSetup) ∧
      argument.stepRule? .stateZeroNetFluxChirality =
        some ([], .zeroFluxChirality) ∧
      argument.stepRule? .supplyBlochCalculation =
        some ([], .blochCalculation) ∧
      argument.stepRule? .supplyBandMassCalculation =
        some ([], .massCalculation) ∧
      argument.stepRule? .stateTimeReversalReference =
        some ([], .referencePhase) ∧
      argument.stepRule? .supplySameSignSelection =
        some ([], .sameSignSelection) ∧
      argument.stepRule? .supplySameSignDeformationCalculation =
        some ([], .deformationCalculation) ∧
      argument.stepRule? .supplyReferenceIndexCalculation =
        some ([], .referenceIndexCalculation) ∧
      argument.stepRule? .supplyTrivialIndexTransportCalculation =
        some ([], .transportCalculation) ∧
      argument.stepRule? .stateAnomalousResponseSetup =
        some ([], .responseSetup) := by
  native_decide

theorem late_source_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyOppositeMassSelection =
        some ([], .oppositeMassSelection) ∧
      argument.stepRule? .supplyDiracLandauCalculation =
        some ([], .landauCalculation) ∧
      argument.stepRule? .supplySpectralFlowCountingCalculation =
        some ([], .countingCalculation) ∧
      argument.stepRule? .stateStredaRelation =
        some ([], .stredaRelation) ∧
      argument.stepRule? .supplyStredaHallCalculation =
        some ([], .stredaCalculation) ∧
      argument.stepRule? .supplyPhaseDiagramCalculation =
        some ([], .phaseDiagramCalculation) ∧
      argument.stepRule? .supplyCriticalFermionCalculation =
        some ([], .criticalCalculation) ∧
      argument.stepRule? .supplyContinuumAmbiguityCalculation =
        some ([], .continuumCalculation) ∧
      argument.stepRule? .supplyLatticeRestorationCalculation =
        some ([], .latticeCalculation) ∧
      argument.stepRule? .stateSpinAndRealizabilityScope =
        some ([], .physicalScope) := by
  native_decide

theorem model_and_trivial_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveBlochHamiltonian =
        some ([.modelSetup, .zeroFluxChirality, .blochCalculation],
          .blochOutput) ∧
      argument.stepRule? .deriveBandMasses =
        some ([.blochOutput, .massCalculation], .massOutput) ∧
      argument.stepRule? .assembleModelResult =
        some ([.modelSetup, .zeroFluxChirality, .blochOutput,
          .massOutput], .modelResult) ∧
      argument.stepRule? .deriveSameSignMasses =
        some ([.massOutput, .sameSignSelection], .sameSign) ∧
      argument.stepRule? .deriveGappedDeformation =
        some ([.sameSign, .deformationCalculation], .deformation) ∧
      argument.stepRule? .deriveReferenceZeroIndex =
        some ([.referencePhase, .referenceIndexCalculation],
          .referenceZeroIndex) ∧
      argument.stepRule? .deriveTrivialIndexTransport =
        some ([.sameSign, .deformation, .referenceZeroIndex,
          .transportCalculation], .transportOutput) ∧
      argument.stepRule? .deriveTrivialPhase =
        some ([.referencePhase, .sameSign, .deformation,
          .referenceZeroIndex, .transportOutput], .trivialPhase) := by
  native_decide

theorem anomalous_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveOppositeMassProbe =
        some ([.massOutput, .oppositeMassSelection],
          .oppositeMassProbe) ∧
      argument.stepRule? .assembleOppositeMassWeakFieldSetup =
        some ([.modelResult, .responseSetup, .oppositeMassProbe],
          .oppositeMassSetup) ∧
      argument.stepRule? .deriveDiracLandauLevels =
        some ([.oppositeMassSetup, .landauCalculation],
          .landauOutput) ∧
      argument.stepRule? .extractZeroModeSpectralFlow =
        some ([.landauOutput], .spectralFlow) ∧
      argument.stepRule? .deriveOneLevelDensityShift =
        some ([.oppositeMassSetup, .spectralFlow,
          .countingCalculation], .densityShift) ∧
      argument.stepRule? .deriveStredaHallOutput =
        some ([.densityShift, .stredaRelation, .stredaCalculation],
          .stredaOutput) ∧
      argument.stepRule? .retainPrintedOppositeMassStredaFormula =
        some ([.densityShift, .stredaRelation, .stredaCalculation],
          .stredaFormula) ∧
      argument.stepRule? .deriveAnomalousPhase =
        some ([.oppositeMassSetup, .landauOutput, .densityShift,
          .stredaRelation, .stredaOutput], .anomalousPhase) ∧
      argument.stepRule? .derivePhaseDiagram =
        some ([.massOutput, .phaseDiagramCalculation], .phaseDiagram) := by
  native_decide

theorem parity_and_scope_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveCriticalUndoubledFermion =
        some ([.phaseDiagram, .criticalCalculation], .criticalFermion) ∧
      argument.stepRule? .deriveContinuumAmbiguity =
        some ([.criticalFermion, .continuumCalculation],
          .continuumAmbiguity) ∧
      argument.stepRule? .deriveLatticeRestoration =
        some ([.continuumAmbiguity, .anomalousPhase,
          .latticeCalculation], .latticeRestoration) ∧
      argument.stepRule? .assembleParityInterpretation =
        some ([.criticalFermion, .continuumAmbiguity,
          .latticeRestoration], .parityInterpretation) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.modelResult, .trivialPhase, .anomalousPhase,
          .phaseDiagram, .parityInterpretation, .physicalScope],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .trivialPhase .deriveBandMasses ∧
      argument.ClaimReliesOnStep
        .stredaFormula .deriveOneLevelDensityShift ∧
      argument.ClaimReliesOnStep .anomalousPhase .assembleModelResult ∧
      argument.ClaimReliesOnStep .phaseDiagram .deriveBandMasses ∧
      argument.ClaimReliesOnStep .parityInterpretation
        .deriveAnomalousPhase ∧
      argument.ClaimReliesOnStep .completeResult
        .assembleParityInterpretation := by
  native_decide

theorem anomalous_route_exposes_printed_mass_and_streda_formula :
    anomalousRoute.outputs.contains .stredaFormula = true ∧
      argument.stepRule? .retainPrintedOppositeMassStredaFormula =
        some ([.densityShift, .stredaRelation, .stredaCalculation],
          .stredaFormula) ∧
      argument.ClaimReliesOnStep
        .stredaFormula .deriveOneLevelDensityShift := by
  native_decide

theorem anomalous_phase_retains_weak_field_approximation :
    argument.ClaimReliesOnJustification
      .anomalousPhase .controlledApproximation := by
  native_decide

theorem lattice_restoration_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .latticeRestoration .interpretiveInference := by
  native_decide

theorem complete_result_retains_realizability_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  native_decide

end PhysicsLogic.Papers.Haldane1988
