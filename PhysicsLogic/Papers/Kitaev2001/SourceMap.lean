import PhysicsLogic.Logic.Route

/-!
# Kitaev 2001 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local semantics in `PhysicsLogic.Papers.Kitaev2001`. This graph does
not supply any physical premise.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kitaev2001

open PhysicsLogic.Logic

inductive Atom where
  | specialPointSetup
  | specialPointCalculation
  | exactBoundaryDoublet
  | boundaryPhaseSetup
  | boundaryRootCalculation
  | boundaryFormulaPackage
  | boundaryPhaseClassification
  | finiteChainSetup
  | finiteSizeTunnelingCalculation
  | finiteSizeFormulaPackage
  | exponentialFiniteSizeSplitting
  | phaseCycleSetup
  | phaseCycleCalculation
  | phaseCycleFormulaPackage
  | parityResolvedPhaseCycle
  | majoranaNumberSetup
  | loopReconnectionCalculation
  | loopFormulaPackage
  | loopParityDiagnostic
  | pfaffianSetup
  | pfaffianCalculation
  | pfaffianFormulaPackage
  | endpointPfaffianFormula
  | weakPairingSetup
  | weakPairingCalculation
  | weakPairingFormulaPackage
  | oddFermiPointCriterion
  | josephsonSetup
  | josephsonCalculation
  | physicalRealizationOpenScope
  | quantumGateFaultToleranceOpenScope
  | qualifiedJosephsonTest
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | specialSetup
  | specialCalculation
  | specialResult
  | boundarySetup
  | boundaryCalculation
  | boundaryFormula
  | boundaryResult
  | finiteSetup
  | finiteCalculation
  | finiteFormula
  | finiteResult
  | cycleSetup
  | cycleCalculation
  | cycleFormula
  | cycleResult
  | numberSetup
  | numberCalculation
  | loopFormula
  | numberResult
  | pfaffianSetup
  | pfaffianCalculation
  | pfaffianFormula
  | pfaffianResult
  | weakSetup
  | weakCalculation
  | weakFormula
  | weakResult
  | josephsonSetup
  | josephsonCalculation
  | realizationOpen
  | faultToleranceOpen
  | josephsonResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSpecialSetup
  | supplySpecialCalculation
  | deriveSpecialResult
  | stateBoundarySetup
  | supplyBoundaryCalculation
  | retainBoundaryFormula
  | deriveBoundaryResult
  | stateFiniteSetup
  | supplyFiniteCalculation
  | retainFiniteFormula
  | deriveFiniteResult
  | stateCycleSetup
  | supplyCycleCalculation
  | retainCycleFormula
  | deriveCycleResult
  | stateNumberSetup
  | supplyNumberCalculation
  | retainLoopFormula
  | deriveNumberResult
  | statePfaffianSetup
  | supplyPfaffianCalculation
  | retainPfaffianFormula
  | derivePfaffianResult
  | stateWeakSetup
  | supplyWeakCalculation
  | retainWeakFormula
  | deriveWeakResult
  | stateJosephsonSetup
  | supplyJosephsonCalculation
  | retainRealizationOpen
  | retainFaultToleranceOpen
  | deriveJosephsonResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | exactSpecialPoint
  | boundaryPhase
  | finiteChain
  | phaseCycle
  | majoranaNumber
  | pfaffianInvariant
  | weakPairingCriterion
  | josephsonTest
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | exactMajoranaPairing
  | boundaryRootClassification
  | finiteLengthTunneling
  | adiabaticParityAction
  | closedLoopParityDiagnostic
  | quadraticPfaffianFormula
  | weakPairingFermiSurfaceCriterion
  | conditionalJosephsonResponse
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. Kitaev, Unpaired Majorana fermions in quantum wires, arXiv:cond-mat/0010440v1 (27 October 2000), published in Physics-Uspekhi 44 (2001)"
    locator := locator ++ ": " ++ description
    relation := relation }

def equation
    (label description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("author TeX equation " ++ label) description relation

def sectionRef
    (sectionName description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("author TeX section " ++ sectionName) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .specialSetup .specialPointSetup .setupPremise
      [sectionRef "1, toy model"
        "select the open spinless superconducting chain at |Delta|=w>0 and mu=0"],
    paperClaim .specialCalculation .specialPointCalculation .intermediate
      [equation "(6)-(7)"
        "rewrite the Hamiltonian in inter-site Majorana pairs and solve its ground-state conditions"
        .reconstructedStep],
    paperClaim .specialResult .exactBoundaryDoublet .mainConclusion
      [equation "(7)"
        "the two unpaired end Majoranas produce orthogonal even- and odd-parity ground states"],

    paperClaim .boundarySetup .boundaryPhaseSetup .setupPremise
      [sectionRef "1, after equation (9)"
        "select the two connected gapped parameter domains of the toy model"],
    paperClaim .boundaryCalculation .boundaryRootCalculation .intermediate
      [equation "(10)"
        "solve the zero-mode roots and impose end-localization and boundary conditions"
        .reconstructedStep],
    paperClaim .boundaryFormula .boundaryFormulaPackage .intermediate
      [sectionRef "1, equations (9)-(10)"
        "retain the bulk-spectrum square-root branches, boundary-root formula, and trivial-versus-Majorana root inequalities"],
    paperClaim .boundaryResult .boundaryPhaseClassification .mainConclusion
      [sectionRef "1, equations (9)-(10)"
        "exclude zero modes in the trivial domain and obtain end modes throughout the superconducting nontrivial domain"],

    paperClaim .finiteSetup .finiteChainSetup .setupPremise
      [sectionRef "1, finite-length discussion"
        "replace the infinite chain by a long finite chain and allow a small parity-preserving interaction"],
    paperClaim .finiteCalculation .finiteSizeTunnelingCalculation .intermediate
      [equation "(11)"
        "calculate the end-mode tunneling Hamiltonian and its exponential length dependence"
        .reconstructedStep],
    paperClaim .finiteFormula .finiteSizeFormulaPackage .intermediate
      [equation "(11)"
        "retain t proportional to exp(-L/l0) and the ground-state splitting equal to t"],
    paperClaim .finiteResult .exponentialFiniteSizeSplitting .mainConclusion
      [sectionRef "1, after equation (11)"
        "the two finite-chain states are exponentially split, and the effective description persists for small interactions"],

    paperClaim .cycleSetup .phaseCycleSetup .setupPremise
      [sectionRef "1, phase-parameter discussion"
        "vary the superconducting phase adiabatically through a closed 2pi cycle"],
    paperClaim .cycleCalculation .phaseCycleCalculation .intermediate
      [equation "(12)"
        "identify the sign change of Majorana operators and the induced unitary on the ground-state sector"
        .reconstructedStep],
    paperClaim .cycleFormula .phaseCycleFormulaPackage .intermediate
      [equation "(12)"
        "retain the +1 even-state and -1 odd-state eigenvalues of the 2pi cycle"],
    paperClaim .cycleResult .parityResolvedPhaseCycle .mainConclusion
      [equation "(12)"
        "the closed phase cycle acts with opposite signs on the two parity states and transfers one electron between ends"],

    paperClaim .numberSetup .majoranaNumberSetup .setupPremise
      [sectionRef "2, opening paragraphs"
        "select a gapped short-range translationally invariant chain and define its Z2 Majorana number"],
    paperClaim .numberCalculation .loopReconnectionCalculation .intermediate
      [equation "(13)"
        "reconnect long chains and compare the effective boundary Hamiltonians and closed-loop ground parities"
        .reconstructedStep],
    paperClaim .loopFormula .loopFormulaPackage .intermediate
      [equation "(13)"
        "retain the closed-loop parity multiplication by the Majorana sign"],
    paperClaim .numberResult .loopParityDiagnostic .mainConclusion
      [equation "(13)"
        "closed-loop parity multiplication diagnoses the Majorana number, which multiplies under stacking"],

    paperClaim .pfaffianSetup .pfaffianSetup .setupPremise
      [sectionRef "2, noninteracting periodic chain"
        "specialize to a nondegenerate quadratic periodic Hamiltonian"],
    paperClaim .pfaffianCalculation .pfaffianCalculation .intermediate
      [equation "(15)-(19)"
        "relate ground parity to the Pfaffian and factor Fourier modes into endpoint and positive paired factors"
        .reconstructedStep],
    paperClaim .pfaffianFormula .pfaffianFormulaPackage .intermediate
      [equation "(20)"
        "retain the product of endpoint Pfaffian signs as the Majorana sign"],
    paperClaim .pfaffianResult .endpointPfaffianFormula .mainConclusion
      [equation "(20)"
        "the Majorana number is the product of the Pfaffian signs at momenta zero and pi"],

    paperClaim .weakSetup .weakPairingSetup .setupPremise
      [sectionRef "2, weak-superconductivity reduction"
        "start from an odd half-zone Fermi-point parity and add a weak symmetry-breaking gap"],
    paperClaim .weakCalculation .weakPairingCalculation .intermediate
      [equation "(21)"
        "reduce the endpoint Pfaffians to normal-state occupation parity and track the gap-opening perturbation"
        .reconstructedStep],
    paperClaim .weakFormula .weakPairingFormulaPackage .intermediate
      [equation "(21)"
        "retain the parity sign from the difference of endpoint negative-eigenvalue counts"],
    paperClaim .weakResult .oddFermiPointCriterion .mainConclusion
      [sectionRef "2, after equation (21)"
        "odd Fermi-point parity gives a negative Majorana number only after superconductivity opens the gap"],

    paperClaim .josephsonSetup .josephsonSetup .setupPremise
      [sectionRef "3, Josephson-junction proposal"
        "place the Majorana wire between superconducting leads and retain localization of the transported quasiparticle"],
    paperClaim .josephsonCalculation .josephsonCalculation .intermediate
      [sectionRef "3, Figure 4 discussion"
        "follow both parity branches through successive 2pi phase changes, recover each branch after 4pi, calculate a fixed-branch current that is not 2pi periodic, and include the finite-length avoided crossing"
        .reconstructedStep],
    paperClaim .realizationOpen .physicalRealizationOpenScope .intermediate
      [sectionRef "3, Speculations about physical realization"
        "physical realization of an M=-1 wire is described as difficult and the proposed scenarios remain speculative"],
    paperClaim .faultToleranceOpen
      .quantumGateFaultToleranceOpenScope .intermediate
      [sectionRef "3, final paragraph"
        "quantum-gate use is only posed as a possibility; no fault-tolerant implementation is established"],
    paperClaim .josephsonResult .qualifiedJosephsonTest .mainConclusion
      [sectionRef "3, Figure 4 discussion"
        "obtain the fractional Josephson effect as a 4pi rather than 2pi fixed-parity current, retain the two-valued 2pi-periodic energy, and keep the realization speculative"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete author manuscript"
        "combine the exact toy model, phase classification, finite-size effect, parity cycle, bulk invariant, weak-pairing criterion, and qualified response proposal"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSpecialSetup, premises := [], conclusion := .specialSetup,
      inference := .introduce, justification := .paperDerivation },
    { id := .supplySpecialCalculation, premises := [],
      conclusion := .specialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSpecialResult,
      premises := [.specialSetup, .specialCalculation],
      conclusion := .specialResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateBoundarySetup, premises := [], conclusion := .boundarySetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .supplyBoundaryCalculation, premises := [],
      conclusion := .boundaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainBoundaryFormula,
      premises := [.boundarySetup, .boundaryCalculation],
      conclusion := .boundaryFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveBoundaryResult,
      premises := [.boundarySetup, .boundaryCalculation, .boundaryFormula],
      conclusion := .boundaryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFiniteSetup, premises := [.boundaryResult],
      conclusion := .finiteSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyFiniteCalculation, premises := [],
      conclusion := .finiteCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainFiniteFormula,
      premises := [.finiteSetup, .finiteCalculation],
      conclusion := .finiteFormula, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .deriveFiniteResult,
      premises := [.finiteSetup, .finiteCalculation, .finiteFormula],
      conclusion := .finiteResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateCycleSetup, premises := [.finiteResult],
      conclusion := .cycleSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyCycleCalculation, premises := [],
      conclusion := .cycleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainCycleFormula,
      premises := [.cycleSetup, .cycleCalculation],
      conclusion := .cycleFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCycleResult,
      premises := [.cycleSetup, .cycleCalculation, .cycleFormula],
      conclusion := .cycleResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateNumberSetup, premises := [], conclusion := .numberSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyNumberCalculation, premises := [],
      conclusion := .numberCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainLoopFormula,
      premises := [.numberSetup, .numberCalculation],
      conclusion := .loopFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveNumberResult,
      premises := [.numberSetup, .numberCalculation, .loopFormula],
      conclusion := .numberResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePfaffianSetup, premises := [.numberResult],
      conclusion := .pfaffianSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyPfaffianCalculation, premises := [],
      conclusion := .pfaffianCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainPfaffianFormula,
      premises := [.pfaffianSetup, .pfaffianCalculation],
      conclusion := .pfaffianFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .derivePfaffianResult,
      premises := [.pfaffianSetup, .pfaffianCalculation, .pfaffianFormula],
      conclusion := .pfaffianResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateWeakSetup, premises := [.pfaffianResult],
      conclusion := .weakSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyWeakCalculation, premises := [],
      conclusion := .weakCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainWeakFormula,
      premises := [.weakSetup, .weakCalculation],
      conclusion := .weakFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveWeakResult,
      premises := [.weakSetup, .weakCalculation, .weakFormula],
      conclusion := .weakResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateJosephsonSetup, premises := [.cycleResult],
      conclusion := .josephsonSetup, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyJosephsonCalculation, premises := [],
      conclusion := .josephsonCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainRealizationOpen, premises := [],
      conclusion := .realizationOpen, inference := .introduce,
      justification := .openObligation },
    { id := .retainFaultToleranceOpen, premises := [],
      conclusion := .faultToleranceOpen, inference := .introduce,
      justification := .openObligation },
    { id := .deriveJosephsonResult,
      premises :=
        [.josephsonSetup, .josephsonCalculation,
          .realizationOpen, .faultToleranceOpen],
      conclusion := .josephsonResult, inference := .logicalComposition,
      justification := .openObligation },

    { id := .assembleCompleteResult,
      premises := [.specialResult, .boundaryResult, .finiteResult,
        .cycleResult, .numberResult, .pfaffianResult, .weakResult,
        .josephsonResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateSpecialSetup =>
      [sectionRef "1" "select the exactly solvable inter-site pairing point"]
  | .supplySpecialCalculation =>
      [equation "(6)-(7)" "diagonalize the special point"
        .reconstructedStep]
  | .deriveSpecialResult =>
      [equation "(7)" "retain the parity-distinguished doublet"]
  | .stateBoundarySetup =>
      [sectionRef "1" "take the infinite-chain gapped domains"]
  | .supplyBoundaryCalculation =>
      [equation "(9)-(10)" "solve localization roots and boundary conditions"
        .reconstructedStep]
  | .retainBoundaryFormula =>
      [sectionRef "1, equations (9)-(10)"
        "retain the selected bulk-spectrum and boundary-root formula package"]
  | .deriveBoundaryResult =>
      [sectionRef "1" "classify trivial and Majorana boundary phases"]
  | .stateFiniteSetup =>
      [sectionRef "1" "return to a long finite chain with weak interaction"]
  | .supplyFiniteCalculation =>
      [equation "(11)" "calculate end-to-end tunneling"
        .reconstructedStep]
  | .retainFiniteFormula =>
      [equation "(11)"
        "retain the selected exponential tunneling and splitting formula package"]
  | .deriveFiniteResult =>
      [sectionRef "1" "retain exponential splitting and interaction stability"]
  | .stateCycleSetup =>
      [sectionRef "1" "select an adiabatic 2pi phase change"]
  | .supplyCycleCalculation =>
      [equation "(12)" "calculate the induced unitary"
        .reconstructedStep]
  | .retainCycleFormula =>
      [equation "(12)"
        "retain the selected parity-cycle eigenvalue formula package"]
  | .deriveCycleResult =>
      [sectionRef "1" "interpret the action as end-to-end electron transfer"]
  | .stateNumberSetup =>
      [sectionRef "2" "define the Z2 Majorana number for a gapped chain"]
  | .supplyNumberCalculation =>
      [equation "(13)" "reconnect loops and compare ground parities"
        .reconstructedStep]
  | .retainLoopFormula =>
      [equation "(13)"
        "retain the selected loop-parity multiplication formula package"]
  | .deriveNumberResult =>
      [sectionRef "2" "establish stacking and loop-parity diagnostics"]
  | .statePfaffianSetup =>
      [sectionRef "2" "specialize to nondegenerate quadratic periodic chains"]
  | .supplyPfaffianCalculation =>
      [equation "(15)-(19)" "perform the Pfaffian and Fourier factorization"
        .reconstructedStep]
  | .retainPfaffianFormula =>
      [equation "(20)"
        "retain the selected endpoint-Pfaffian formula package"]
  | .derivePfaffianResult =>
      [equation "(20)" "retain the endpoint-Pfaffian formula"]
  | .stateWeakSetup =>
      [sectionRef "2" "select weak pairing and odd Fermi-point parity"]
  | .supplyWeakCalculation =>
      [equation "(21)" "reduce endpoint signs to normal-state occupation parity"
        .reconstructedStep]
  | .retainWeakFormula =>
      [equation "(21)"
        "retain the selected weak-pairing parity formula package"]
  | .deriveWeakResult =>
      [sectionRef "2" "require the superconducting perturbation to open a gap"]
  | .stateJosephsonSetup =>
      [sectionRef "3" "propose the wire junction and localized branch"]
  | .supplyJosephsonCalculation =>
      [sectionRef "3"
        "calculate 2pi branch exchange, 4pi branch return, the non-2pi fixed-branch current, and the avoided crossing"
        .reconstructedStep]
  | .retainRealizationOpen =>
      [sectionRef "3, Speculations about physical realization"
        "retain the unestablished material-realization scope"]
  | .retainFaultToleranceOpen =>
      [sectionRef "3, final paragraph"
        "retain the unestablished fault-tolerant-gate scope"]
  | .deriveJosephsonResult =>
      [sectionRef "3" "retain the response as a conditional experimental test"]
  | .assembleCompleteResult =>
      [originalPaper "complete author manuscript"
        "assemble all eight scoped routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def exactSpecialPointRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactSpecialPoint, kind := .exactMajoranaPairing,
    dependsOn := [],
    steps := [.stateSpecialSetup, .supplySpecialCalculation,
      .deriveSpecialResult],
    outputs := [.specialResult] }

def boundaryPhaseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryPhase, kind := .boundaryRootClassification,
    dependsOn := [],
    steps := [.stateBoundarySetup, .supplyBoundaryCalculation,
      .retainBoundaryFormula, .deriveBoundaryResult],
    outputs := [.boundaryFormula, .boundaryResult] }

def finiteChainRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteChain, kind := .finiteLengthTunneling,
    dependsOn := [.boundaryPhase],
    steps := [.stateFiniteSetup, .supplyFiniteCalculation,
      .retainFiniteFormula, .deriveFiniteResult],
    outputs := [.finiteFormula, .finiteResult] }

def phaseCycleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phaseCycle, kind := .adiabaticParityAction,
    dependsOn := [.finiteChain],
    steps := [.stateCycleSetup, .supplyCycleCalculation,
      .retainCycleFormula, .deriveCycleResult],
    outputs := [.cycleFormula, .cycleResult] }

def majoranaNumberRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .majoranaNumber, kind := .closedLoopParityDiagnostic,
    dependsOn := [],
    steps := [.stateNumberSetup, .supplyNumberCalculation,
      .retainLoopFormula, .deriveNumberResult],
    outputs := [.loopFormula, .numberResult] }

def pfaffianRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pfaffianInvariant, kind := .quadraticPfaffianFormula,
    dependsOn := [.majoranaNumber],
    steps := [.statePfaffianSetup, .supplyPfaffianCalculation,
      .retainPfaffianFormula, .derivePfaffianResult],
    outputs := [.pfaffianFormula, .pfaffianResult] }

def weakPairingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .weakPairingCriterion,
    kind := .weakPairingFermiSurfaceCriterion,
    dependsOn := [.pfaffianInvariant],
    steps := [.stateWeakSetup, .supplyWeakCalculation,
      .retainWeakFormula, .deriveWeakResult],
    outputs := [.weakFormula, .weakResult] }

def josephsonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .josephsonTest, kind := .conditionalJosephsonResponse,
    dependsOn := [.phaseCycle],
    steps := [.stateJosephsonSetup, .supplyJosephsonCalculation,
      .retainRealizationOpen, .retainFaultToleranceOpen,
      .deriveJosephsonResult],
    outputs := [.josephsonResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.exactSpecialPoint, .boundaryPhase, .finiteChain,
      .phaseCycle, .majoranaNumber, .pfaffianInvariant,
      .weakPairingCriterion, .josephsonTest],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [exactSpecialPointRoute, boundaryPhaseRoute, finiteChainRoute,
    phaseCycleRoute, majoranaNumberRoute, pfaffianRoute,
    weakPairingRoute, josephsonRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kitaev unpaired Majorana fermions in quantum wires"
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
    exactSpecialPointRoute.dependsOn = [] ∧
      boundaryPhaseRoute.dependsOn = [] ∧
      finiteChainRoute.dependsOn = [.boundaryPhase] ∧
      phaseCycleRoute.dependsOn = [.finiteChain] ∧
      majoranaNumberRoute.dependsOn = [] ∧
      pfaffianRoute.dependsOn = [.majoranaNumber] ∧
      weakPairingRoute.dependsOn = [.pfaffianInvariant] ∧
      josephsonRoute.dependsOn = [.phaseCycle] ∧
      completeRoute.dependsOn =
        [.exactSpecialPoint, .boundaryPhase, .finiteChain,
          .phaseCycle, .majoranaNumber, .pfaffianInvariant,
          .weakPairingCriterion, .josephsonTest] := by
  native_decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySpecialCalculation =
        some ([], .specialCalculation) ∧
      argument.stepRule? .supplyBoundaryCalculation =
        some ([], .boundaryCalculation) ∧
      argument.stepRule? .supplyFiniteCalculation =
        some ([], .finiteCalculation) ∧
      argument.stepRule? .supplyCycleCalculation =
        some ([], .cycleCalculation) ∧
      argument.stepRule? .supplyNumberCalculation =
        some ([], .numberCalculation) ∧
      argument.stepRule? .supplyPfaffianCalculation =
        some ([], .pfaffianCalculation) ∧
      argument.stepRule? .supplyWeakCalculation =
        some ([], .weakCalculation) ∧
      argument.stepRule? .supplyJosephsonCalculation =
        some ([], .josephsonCalculation) := by
  native_decide

theorem dependent_setup_steps_name_certified_outputs :
    argument.stepRule? .stateFiniteSetup =
        some ([.boundaryResult], .finiteSetup) ∧
      argument.stepRule? .stateCycleSetup =
        some ([.finiteResult], .cycleSetup) ∧
      argument.stepRule? .statePfaffianSetup =
        some ([.numberResult], .pfaffianSetup) ∧
      argument.stepRule? .stateWeakSetup =
        some ([.pfaffianResult], .weakSetup) ∧
      argument.stepRule? .stateJosephsonSetup =
        some ([.cycleResult], .josephsonSetup) := by
  native_decide

theorem josephson_open_obligations_are_independent_hypotheses :
    argument.stepRule? .retainRealizationOpen =
        some ([], .realizationOpen) ∧
      argument.stepRule? .retainFaultToleranceOpen =
        some ([], .faultToleranceOpen) := by
  native_decide

theorem formula_packages_are_retained_from_exact_stage_inputs :
    argument.stepRule? .retainBoundaryFormula =
        some ([.boundarySetup, .boundaryCalculation], .boundaryFormula) /\
      argument.stepRule? .retainFiniteFormula =
        some ([.finiteSetup, .finiteCalculation], .finiteFormula) /\
      argument.stepRule? .retainCycleFormula =
        some ([.cycleSetup, .cycleCalculation], .cycleFormula) /\
      argument.stepRule? .retainLoopFormula =
        some ([.numberSetup, .numberCalculation], .loopFormula) /\
      argument.stepRule? .retainPfaffianFormula =
        some ([.pfaffianSetup, .pfaffianCalculation], .pfaffianFormula) /\
      argument.stepRule? .retainWeakFormula =
        some ([.weakSetup, .weakCalculation], .weakFormula) := by
  native_decide

theorem result_steps_apply_selected_setups_contracts_and_scope :
    argument.stepRule? .deriveSpecialResult =
        some ([.specialSetup, .specialCalculation], .specialResult) ∧
      argument.stepRule? .deriveBoundaryResult =
        some ([.boundarySetup, .boundaryCalculation, .boundaryFormula],
          .boundaryResult) ∧
      argument.stepRule? .deriveFiniteResult =
        some ([.finiteSetup, .finiteCalculation, .finiteFormula],
          .finiteResult) ∧
      argument.stepRule? .deriveCycleResult =
        some ([.cycleSetup, .cycleCalculation, .cycleFormula],
          .cycleResult) ∧
      argument.stepRule? .deriveNumberResult =
        some ([.numberSetup, .numberCalculation, .loopFormula],
          .numberResult) ∧
      argument.stepRule? .derivePfaffianResult =
        some ([.pfaffianSetup, .pfaffianCalculation, .pfaffianFormula],
          .pfaffianResult) ∧
      argument.stepRule? .deriveWeakResult =
        some ([.weakSetup, .weakCalculation, .weakFormula],
          .weakResult) ∧
      argument.stepRule? .deriveJosephsonResult =
        some
          ([.josephsonSetup, .josephsonCalculation,
            .realizationOpen, .faultToleranceOpen],
            .josephsonResult) := by
  native_decide

theorem complete_step_applies_exact_route_outputs :
    argument.stepRule? .assembleCompleteResult =
      some ([.specialResult, .boundaryResult, .finiteResult,
        .cycleResult, .numberResult, .pfaffianResult, .weakResult,
        .josephsonResult], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .finiteSetup .deriveBoundaryResult ∧
      argument.ClaimReliesOnStep
        .finiteResult .deriveBoundaryResult ∧
      argument.ClaimReliesOnStep
        .cycleSetup .deriveFiniteResult ∧
      argument.ClaimReliesOnStep
        .cycleResult .deriveFiniteResult ∧
      argument.ClaimReliesOnStep
        .pfaffianSetup .deriveNumberResult ∧
      argument.ClaimReliesOnStep
        .pfaffianResult .deriveNumberResult ∧
      argument.ClaimReliesOnStep
        .weakSetup .derivePfaffianResult ∧
      argument.ClaimReliesOnStep
        .weakResult .derivePfaffianResult ∧
      argument.ClaimReliesOnStep
        .josephsonSetup .deriveCycleResult ∧
      argument.ClaimReliesOnStep
        .josephsonResult .deriveCycleResult := by
  native_decide

theorem finite_result_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .finiteResult .controlledApproximation := by
  native_decide

theorem cycle_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .cycleResult .interpretiveInference := by
  native_decide

theorem pfaffian_result_retains_deferred_calculation_status :
    argument.ClaimReliesOnJustification
      .pfaffianResult .deferredCalculation := by
  native_decide

theorem josephson_result_retains_expectation_and_open_scope :
    argument.ClaimReliesOnJustification
        .josephsonResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .josephsonResult .openObligation := by
  native_decide

end PhysicsLogic.Papers.Kitaev2001
