import PhysicsLogic.Logic.Route

/-!
# Thouless 1983 Source Map

Auxiliary provenance, epistemic classification, and route order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ThoulessTransport1983

open PhysicsLogic.Logic

inductive Atom where
  | infiniteFilledBandSetup
  | adiabaticCurrentFormulaCalculation
  | printedFilledBandCurrentFormulaTwoSeven
  | adiabaticCurrentFormulaResult
  | finiteTorusWeakPotentialExample
  | finiteTorusNonquantizationCalculation
  | finiteTorusNonquantizationResult
  | bandGapAdiabaticFollowingCalculation
  | filledBandIntegratedTransportCalculation
  | chernIntegerIndexCalculation
  | particleIndexCorrespondenceCalculation
  | quantizedParticleTransport
  | blochSubstitutionCalculation
  | transportIntegralCalculation
  | printedFilledBandTransportFormulaFourFive
  | topologicalIndexInterpretationCalculation
  | blochAndChernCalculation
  | singularityAndNodeFluxCalculation
  | topologicalInterpretation
  | competingPeriodSetup
  | phaseShiftIntegerCalculation
  | commensurateTranslationCalculation
  | gapClosureQualification
  | singleCrossingHalfIntegerQualification
  | incommensurateContinuityExpectation
  | competingPeriodClassification
  | typeASolitonScope
  | typeBSolitonSetup
  | solitonTranslationCalculations
  | prangeChargeCalculation
  | solitonChargeResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | infiniteSetup
  | currentCalculation
  | currentFormula
  | currentResult
  | torusExample
  | torusCalculation
  | torusResult
  | followingCalculation
  | transportCalculation
  | indexCalculation
  | correspondenceCalculation
  | quantizedTransport
  | blochSubstitution
  | transportIntegral
  | transportFormula
  | topologyCalculation
  | chernCalculation
  | nodeCalculation
  | topologyResult
  | competingSetup
  | phaseInteger
  | translationRelation
  | gapClosure
  | halfInteger
  | incommensurateExpectation
  | competingResult
  | typeAScope
  | typeBSetup
  | solitonTranslations
  | prangeCalculation
  | solitonResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateInfiniteSetup
  | calculateAdiabaticCurrents
  | retainPrintedCurrentFormula
  | deriveCurrentResult
  | stateTorusExample
  | calculateTorusTransfer
  | deriveTorusResult
  | calculateBandFollowing
  | calculateFilledBandTransport
  | calculateChernIndex
  | calculateParticleCorrespondence
  | deriveQuantizedTransport
  | stateBlochSubstitution
  | stateTransportIntegral
  | retainPrintedTransportFormula
  | supplyTopologicalIndexCalculation
  | calculateBlochChernReading
  | calculateNodeFluxReading
  | deriveTopologyResult
  | stateCompetingSetup
  | calculatePhaseInteger
  | calculateTranslationRelation
  | retainGapClosureQualification
  | retainHalfIntegerQualification
  | stateIncommensurateExpectation
  | deriveCompetingResult
  | stateTypeAScope
  | stateTypeBSetup
  | calculateSolitonTranslations
  | calculatePrangeRelation
  | deriveSolitonResult
  | deriveCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | adiabaticCurrentFormulas
  | finiteTorusTransfer
  | infiniteFilledBandQuantization
  | topologicalReadings
  | competingPeriods
  | solitonCharges
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | adiabaticExpansionAndCurrent
  | continuouslyVariableFiniteTransfer
  | integerInfinitePeriodicTransport
  | chernSingularityAndNodeInterpretation
  | gapClassificationByPhaseTransport
  | constrainedSolitonCharge
  | completeScopedArgument
deriving DecidableEq, Repr

def originalPaper
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. J. Thouless, Quantization of Particle Transport, Physical Review B 27, 6083-6087 (1983)"
    locator := "journal page " ++ page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .infiniteSetup .infiniteFilledBandSetup .setupPremise
      [originalPaper "6083-6084, section II"
        "select a Schrodinger potential periodic in time and one spatial coordinate, slow variation, an infinite periodic system, full bands, and a Fermi energy in a gap"],
    paperClaim .currentCalculation .adiabaticCurrentFormulaCalculation
      .intermediate
      [originalPaper "6083-6084, eqs. (2.3)-(2.7)"
        "expand in instantaneous eigenfunctions and calculate first-order current density, torus, Green-function, and infinite filled-band current formulas"],
    paperClaim .currentFormula
      .printedFilledBandCurrentFormulaTwoSeven .intermediate
      [originalPaper "6084, eq. (2.7)"
        "retain the filled-band Bloch current with hbar-squared over 2 pi m, occupation weights, band-energy denominator, and paired matrix elements"],
    paperClaim .currentResult .adiabaticCurrentFormulaResult .mainConclusion
      [originalPaper "6083-6084"
        "retain the distinct finite-torus and infinite-filled-band current formulas"
        .normalizedStatement],

    paperClaim .torusExample .finiteTorusWeakPotentialExample .setupPremise
      [originalPaper "6084, eqs. (3.1)-(3.3)"
        "choose a moving delta potential on a one-dimensional torus and evaluate it in the weak-potential regime"],
    paperClaim .torusCalculation .finiteTorusNonquantizationCalculation
      .intermediate
      [originalPaper "6084, eqs. (3.4)-(3.6)"
        "calculate ground- and excited-state transfer values that depend continuously on potential strength"],
    paperClaim .torusResult .finiteTorusNonquantizationResult .mainConclusion
      [originalPaper "6083-6084, sections I and III"
        "conclude that integrated transfer on a finite torus is not generally quantized"],

    paperClaim .followingCalculation .bandGapAdiabaticFollowingCalculation
      .intermediate
      [originalPaper "6083-6084"
        "use the adiabatic approximation for the slowly varying filled-band sector"],
    paperClaim .transportCalculation .filledBandIntegratedTransportCalculation
      .intermediate
      [originalPaper "6084-6085, eqs. (2.7) and (4.3)-(4.5)"
        "integrate the filled-band current over one parameter period"],
    paperClaim .indexCalculation .chernIntegerIndexCalculation .intermediate
      [originalPaper "6085, eq. (4.5)"
        "identify the two-parameter integral with a first Chern class and hence an integer"],
    paperClaim .correspondenceCalculation .particleIndexCorrespondenceCalculation
      .intermediate
      [originalPaper "6085"
        "identify that integer with the number of particles transported in one period"],
    paperClaim .quantizedTransport .quantizedParticleTransport .mainConclusion
      [originalPaper "6083, 6085"
        "conclude that filled bands in the infinite periodic system transport an integer number of particles per period"],

    paperClaim .blochSubstitution .blochSubstitutionCalculation
      .intermediate
      [originalPaper "6084-6085, eqs. (4.1)-(4.3)"
        "perform the Bloch derivative substitution before evaluating the two-parameter transport integral"],
    paperClaim .transportIntegral .transportIntegralCalculation
      .intermediate
      [originalPaper "6084-6085, eqs. (4.3)-(4.5)"
        "evaluate the two-parameter filled-band transport integral"],
    paperClaim .transportFormula
      .printedFilledBandTransportFormulaFourFive .intermediate
      [originalPaper "6085, eq. (4.5)"
        "retain the occupied-band time-momentum curvature integral with its i over 2 pi prefactor and explicit period and Brillouin-zone bounds"],
    paperClaim .topologyCalculation
      .topologicalIndexInterpretationCalculation .intermediate
      [originalPaper "6085, eqs. (4.5)-(4.6)"
        "identify the Chern, singularity-sum, and node-flux readings from the selected transport, substitution, and integral"
        .reconstructedStep],
    paperClaim .chernCalculation .blochAndChernCalculation .intermediate
      [originalPaper "6084-6085, eqs. (4.1)-(4.5)"
        "perform the Bloch derivative substitution and interpret the transport integral as the first Chern class"],
    paperClaim .nodeCalculation .singularityAndNodeFluxCalculation .intermediate
      [originalPaper "6085, eq. (4.6)"
        "rewrite the same invariant as signed phase singularities and as net wavefunction-node flux through a reference point"],
    paperClaim .topologyResult .topologicalInterpretation .mainConclusion
      [originalPaper "6085"
        "retain the Chern, singularity-sum, and node-flux readings as equivalent calculations of the selected transport index"],

    paperClaim .competingSetup .competingPeriodSetup .setupPremise
      [originalPaper "6086, eq. (5.1)"
        "select a one-dimensional potential with competing phase-shifted periods and a nonempty phase family whose Fermi crossing stays strictly inside the energy gap at every phase"],
    paperClaim .phaseInteger .phaseShiftIntegerCalculation .intermediate
      [originalPaper "6086, eq. (5.2)"
        "if the gap remains open at every phase, assign a phase-independent integer transport index to the adiabatic unit shift of the selected component"],
    paperClaim .translationRelation .commensurateTranslationCalculation
      .intermediate
      [originalPaper "6086, eq. (5.3)"
        "for a nonempty commensurate component family with positive least common period g = p_i g_i, retain the printed integer relation sum_i p_i t_i = m for the particle count in g"],
    paperClaim .gapClosure .gapClosureQualification .intermediate
      [originalPaper "6086"
        "state that if the gap closes the phase transport index may depend on the other phases"],
    paperClaim .halfInteger .singleCrossingHalfIntegerQualification
      .intermediate
      [originalPaper "6086"
        "state that a loop through a single level crossing can give half-integer transfer because the wavefunction changes sign"],
    paperClaim .incommensurateExpectation .incommensurateContinuityExpectation
      .intermediate
      [originalPaper "6086, eq. (5.4)"
        "suggest by continuity that the relation extends to incommensurate potentials"],
    paperClaim .competingResult .competingPeriodClassification .mainConclusion
      [originalPaper "6086"
        "assemble the inhabited all-phase open gap, phase-independent integer indices, printed sum_i p_i t_i = m relation, gap-closing qualification, and expectational incommensurate extension"],

    paperClaim .typeAScope .typeASolitonScope .intermediate
      [originalPaper "6086, section VI"
        "type-(a) solitons must alternate with antisolitons and their charge is not constrained by the transport theorem"],
    paperClaim .typeBSetup .typeBSolitonSetup .setupPremise
      [originalPaper "6086-6087, Fig. 1 and eq. (6.1)"
        "select repeatable type-(b) solitons and construct a large periodic array with a band gap"],
    paperClaim .solitonTranslations .solitonTranslationCalculations
      .intermediate
      [originalPaper "6087"
        "apply integer transport both to whole-system translation and to soliton displacement relative to the translated system"],
    paperClaim .prangeCalculation .prangeChargeCalculation .intermediate
      [originalPaper "6087"
        "derive Prange's soliton-charge relation and the condition tying any fractional part to net chain charge"],
    paperClaim .solitonResult .solitonChargeResult .mainConclusion
      [originalPaper "6087"
        "retain the unconstrained type-(a) case and the conditional type-(b) charge relation"],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "6083-6087"
        "assemble current, finite-torus, infinite transport, topological, competing-period, and soliton routes"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateInfiniteSetup, premises := [], conclusion := .infiniteSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .calculateAdiabaticCurrents, premises := [],
      conclusion := .currentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedCurrentFormula,
      premises := [.infiniteSetup, .currentCalculation],
      conclusion := .currentFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCurrentResult,
      premises := [.infiniteSetup, .currentCalculation, .currentFormula],
      conclusion := .currentResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTorusExample, premises := [], conclusion := .torusExample,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .calculateTorusTransfer, premises := [],
      conclusion := .torusCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveTorusResult,
      premises := [.torusExample, .torusCalculation],
      conclusion := .torusResult, inference := .obstruction,
      justification := .paperDerivation },

    { id := .calculateBandFollowing, premises := [],
      conclusion := .followingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateFilledBandTransport, premises := [],
      conclusion := .transportCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateChernIndex, premises := [],
      conclusion := .indexCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateParticleCorrespondence, premises := [],
      conclusion := .correspondenceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveQuantizedTransport,
      premises := [.infiniteSetup, .followingCalculation,
        .transportCalculation, .indexCalculation, .correspondenceCalculation],
      conclusion := .quantizedTransport, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateBlochSubstitution, premises := [],
      conclusion := .blochSubstitution, inference := .computation,
      justification := .paperDerivation },
    { id := .stateTransportIntegral, premises := [],
      conclusion := .transportIntegral, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedTransportFormula,
      premises := [.transportIntegral],
      conclusion := .transportFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyTopologicalIndexCalculation, premises := [],
      conclusion := .topologyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateBlochChernReading,
      premises := [.quantizedTransport, .blochSubstitution,
        .transportIntegral, .topologyCalculation],
      conclusion := .chernCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .calculateNodeFluxReading,
      premises := [.quantizedTransport, .blochSubstitution,
        .transportIntegral, .topologyCalculation],
      conclusion := .nodeCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveTopologyResult,
      premises := [.chernCalculation, .nodeCalculation, .transportFormula],
      conclusion := .topologyResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCompetingSetup, premises := [],
      conclusion := .competingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculatePhaseInteger, premises := [],
      conclusion := .phaseInteger, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateTranslationRelation, premises := [],
      conclusion := .translationRelation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainGapClosureQualification, premises := [],
      conclusion := .gapClosure, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainHalfIntegerQualification, premises := [],
      conclusion := .halfInteger, inference := .computation,
      justification := .paperDerivation },
    { id := .stateIncommensurateExpectation, premises := [],
      conclusion := .incommensurateExpectation,
      inference := .transport, justification := .authorExpectation },
    { id := .deriveCompetingResult,
      premises := [.competingSetup, .phaseInteger, .translationRelation,
        .gapClosure, .halfInteger, .incommensurateExpectation],
      conclusion := .competingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTypeAScope, premises := [], conclusion := .typeAScope,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateTypeBSetup, premises := [], conclusion := .typeBSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .calculateSolitonTranslations, premises := [],
      conclusion := .solitonTranslations, inference := .transport,
      justification := .paperDerivation },
    { id := .calculatePrangeRelation, premises := [],
      conclusion := .prangeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSolitonResult,
      premises := [.quantizedTransport, .typeAScope, .typeBSetup,
        .solitonTranslations, .prangeCalculation],
      conclusion := .solitonResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .deriveCompleteResult,
      premises := [.currentResult, .torusResult, .quantizedTransport,
        .topologyResult, .competingResult, .solitonResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateInfiniteSetup =>
      [originalPaper "6083-6084" "infinite filled-band setup"]
  | .calculateAdiabaticCurrents =>
      [originalPaper "6083-6084, eqs. (2.3)-(2.7)" "current formulas"]
  | .retainPrintedCurrentFormula =>
      [originalPaper "6084, eq. (2.7)" "printed filled-band current formula"]
  | .deriveCurrentResult =>
      [originalPaper "6084" "finite and infinite current formulas"]
  | .stateTorusExample =>
      [originalPaper "6084, eqs. (3.1)-(3.3)" "moving weak potential"]
  | .calculateTorusTransfer =>
      [originalPaper "6084, eqs. (3.4)-(3.6)" "continuous transfer values"]
  | .deriveTorusResult =>
      [originalPaper "6083-6084" "finite torus is not quantized"]
  | .calculateBandFollowing =>
      [originalPaper "6083-6084" "adiabatic filled-band following"]
  | .calculateFilledBandTransport =>
      [originalPaper "6084-6085" "integrated filled-band transport"]
  | .calculateChernIndex =>
      [originalPaper "6085, eq. (4.5)" "integer first Chern class"]
  | .calculateParticleCorrespondence =>
      [originalPaper "6085" "index equals particles transported"]
  | .deriveQuantizedTransport =>
      [originalPaper "6083, 6085" "integer transport conclusion"]
  | .stateBlochSubstitution =>
      [originalPaper "6084-6085, eqs. (4.1)-(4.3)"
        "Bloch derivative substitution"]
  | .stateTransportIntegral =>
      [originalPaper "6084-6085, eqs. (4.3)-(4.5)"
        "two-parameter transport integral"]
  | .retainPrintedTransportFormula =>
      [originalPaper "6085, eq. (4.5)" "printed filled-band transport formula"]
  | .supplyTopologicalIndexCalculation =>
      [originalPaper "6085, eqs. (4.5)-(4.6)"
        "Chern, singularity, and node-flux calculation"
        .reconstructedStep]
  | .calculateBlochChernReading =>
      [originalPaper "6084-6085, eqs. (4.1)-(4.5)" "Bloch/Chern route"]
  | .calculateNodeFluxReading =>
      [originalPaper "6085, eq. (4.6)" "singularity and node-flux route"]
  | .deriveTopologyResult =>
      [originalPaper "6085" "equivalent index readings"]
  | .stateCompetingSetup =>
      [originalPaper "6086, eq. (5.1)" "competing periods"]
  | .calculatePhaseInteger =>
      [originalPaper "6086, eq. (5.2)" "phase transport integer"]
  | .calculateTranslationRelation =>
      [originalPaper "6086, eq. (5.3)" "commensurate relation"]
  | .retainGapClosureQualification =>
      [originalPaper "6086" "gap-closing qualification"]
  | .retainHalfIntegerQualification =>
      [originalPaper "6086" "single-crossing half integer"]
  | .stateIncommensurateExpectation =>
      [originalPaper "6086, eq. (5.4)" "continuity expectation"]
  | .deriveCompetingResult =>
      [originalPaper "6086" "competing-period classification"]
  | .stateTypeAScope =>
      [originalPaper "6086" "type-(a) unconstrained charge"]
  | .stateTypeBSetup =>
      [originalPaper "6086-6087, Fig. 1" "repeatable soliton array"]
  | .calculateSolitonTranslations =>
      [originalPaper "6087" "two integer translation cycles"]
  | .calculatePrangeRelation =>
      [originalPaper "6087" "Prange charge relation"]
  | .deriveSolitonResult =>
      [originalPaper "6087" "scoped soliton-charge result"]
  | .deriveCompleteResult =>
      [originalPaper "6083-6087" "complete paper argument"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def currentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .adiabaticCurrentFormulas,
    kind := .adiabaticExpansionAndCurrent,
    dependsOn := [],
    steps := [.stateInfiniteSetup, .calculateAdiabaticCurrents,
      .retainPrintedCurrentFormula, .deriveCurrentResult],
    outputs := [.infiniteSetup, .currentResult] }

def torusRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteTorusTransfer,
    kind := .continuouslyVariableFiniteTransfer,
    dependsOn := [],
    steps := [.stateTorusExample, .calculateTorusTransfer,
      .deriveTorusResult],
    outputs := [.torusResult] }

def infiniteRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteFilledBandQuantization,
    kind := .integerInfinitePeriodicTransport,
    dependsOn := [.adiabaticCurrentFormulas],
    steps := [.calculateBandFollowing, .calculateFilledBandTransport,
      .calculateChernIndex, .calculateParticleCorrespondence,
      .deriveQuantizedTransport],
    outputs := [.quantizedTransport] }

def topologyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .topologicalReadings,
    kind := .chernSingularityAndNodeInterpretation,
    dependsOn := [.infiniteFilledBandQuantization],
    steps := [.stateBlochSubstitution, .stateTransportIntegral,
      .retainPrintedTransportFormula,
      .supplyTopologicalIndexCalculation, .calculateBlochChernReading,
      .calculateNodeFluxReading,
      .deriveTopologyResult],
    outputs := [.topologyResult] }

def competingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .competingPeriods,
    kind := .gapClassificationByPhaseTransport,
    dependsOn := [],
    steps := [.stateCompetingSetup, .calculatePhaseInteger,
      .calculateTranslationRelation, .retainGapClosureQualification,
      .retainHalfIntegerQualification, .stateIncommensurateExpectation,
      .deriveCompetingResult],
    outputs := [.competingResult] }

def solitonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .solitonCharges,
    kind := .constrainedSolitonCharge,
    dependsOn := [.infiniteFilledBandQuantization],
    steps := [.stateTypeAScope, .stateTypeBSetup,
      .calculateSolitonTranslations, .calculatePrangeRelation,
      .deriveSolitonResult],
    outputs := [.solitonResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper,
    kind := .completeScopedArgument,
    dependsOn := [.adiabaticCurrentFormulas, .finiteTorusTransfer,
      .infiniteFilledBandQuantization, .topologicalReadings,
      .competingPeriods, .solitonCharges],
    steps := [.deriveCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [currentRoute, torusRoute, infiniteRoute, topologyRoute, competingRoute,
    solitonRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Thouless quantization of particle transport (1983)"
    sources := [originalPaper "6083-6087" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .quantizedTransport }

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
      torusRoute.dependsOn = [] ∧
      infiniteRoute.dependsOn = [.adiabaticCurrentFormulas] ∧
      topologyRoute.dependsOn = [.infiniteFilledBandQuantization] ∧
      competingRoute.dependsOn = [] ∧
      solitonRoute.dependsOn = [.infiniteFilledBandQuantization] ∧
      completeRoute.dependsOn =
        [.adiabaticCurrentFormulas, .finiteTorusTransfer,
          .infiniteFilledBandQuantization, .topologicalReadings,
          .competingPeriods, .solitonCharges] := by
  native_decide

theorem current_torus_infinite_and_topology_contracts_are_premise_free :
    argument.stepRule? .stateInfiniteSetup =
        some ([], .infiniteSetup) ∧
      argument.stepRule? .calculateAdiabaticCurrents =
        some ([], .currentCalculation) ∧
      argument.stepRule? .stateTorusExample =
        some ([], .torusExample) ∧
      argument.stepRule? .calculateTorusTransfer =
        some ([], .torusCalculation) ∧
      argument.stepRule? .calculateBandFollowing =
        some ([], .followingCalculation) ∧
      argument.stepRule? .calculateFilledBandTransport =
        some ([], .transportCalculation) ∧
      argument.stepRule? .calculateChernIndex =
        some ([], .indexCalculation) ∧
      argument.stepRule? .calculateParticleCorrespondence =
        some ([], .correspondenceCalculation) ∧
      argument.stepRule? .stateBlochSubstitution =
        some ([], .blochSubstitution) ∧
      argument.stepRule? .stateTransportIntegral =
        some ([], .transportIntegral) ∧
      argument.stepRule? .supplyTopologicalIndexCalculation =
        some ([], .topologyCalculation) := by
  native_decide

theorem competing_and_soliton_contracts_are_premise_free :
    argument.stepRule? .stateCompetingSetup =
        some ([], .competingSetup) ∧
      argument.stepRule? .calculatePhaseInteger =
        some ([], .phaseInteger) ∧
      argument.stepRule? .calculateTranslationRelation =
        some ([], .translationRelation) ∧
      argument.stepRule? .retainGapClosureQualification =
        some ([], .gapClosure) ∧
      argument.stepRule? .retainHalfIntegerQualification =
        some ([], .halfInteger) ∧
      argument.stepRule? .stateIncommensurateExpectation =
        some ([], .incommensurateExpectation) ∧
      argument.stepRule? .stateTypeAScope =
        some ([], .typeAScope) ∧
      argument.stepRule? .stateTypeBSetup =
        some ([], .typeBSetup) ∧
      argument.stepRule? .calculateSolitonTranslations =
        some ([], .solitonTranslations) ∧
      argument.stepRule? .calculatePrangeRelation =
        some ([], .prangeCalculation) := by
  native_decide

theorem early_result_steps_apply_exact_physical_predecessors :
    argument.stepRule? .retainPrintedCurrentFormula =
        some ([.infiniteSetup, .currentCalculation], .currentFormula) ∧
      argument.stepRule? .deriveCurrentResult =
        some ([.infiniteSetup, .currentCalculation, .currentFormula],
          .currentResult) ∧
      argument.stepRule? .deriveTorusResult =
        some ([.torusExample, .torusCalculation], .torusResult) ∧
      argument.stepRule? .deriveQuantizedTransport =
        some ([.infiniteSetup, .followingCalculation,
          .transportCalculation, .indexCalculation,
          .correspondenceCalculation], .quantizedTransport) ∧
      argument.stepRule? .retainPrintedTransportFormula =
        some ([.transportIntegral], .transportFormula) ∧
      argument.stepRule? .calculateBlochChernReading =
        some ([.quantizedTransport, .blochSubstitution,
          .transportIntegral, .topologyCalculation],
          .chernCalculation) ∧
      argument.stepRule? .calculateNodeFluxReading =
        some ([.quantizedTransport, .blochSubstitution,
          .transportIntegral, .topologyCalculation],
          .nodeCalculation) ∧
      argument.stepRule? .deriveTopologyResult =
        some ([.chernCalculation, .nodeCalculation, .transportFormula],
          .topologyResult) := by
  native_decide

theorem late_result_steps_apply_exact_physical_predecessors :
    argument.stepRule? .deriveCompetingResult =
        some ([.competingSetup, .phaseInteger, .translationRelation,
          .gapClosure, .halfInteger, .incommensurateExpectation],
          .competingResult) ∧
      argument.stepRule? .deriveSolitonResult =
        some ([.quantizedTransport, .typeAScope, .typeBSetup,
          .solitonTranslations, .prangeCalculation],
          .solitonResult) ∧
      argument.stepRule? .deriveCompleteResult =
        some ([.currentResult, .torusResult, .quantizedTransport,
          .topologyResult, .competingResult, .solitonResult],
          .completeResult) := by
  native_decide

theorem torus_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .torusResult .controlledApproximation := by
  decide

theorem competing_result_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .competingResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.ThoulessTransport1983
