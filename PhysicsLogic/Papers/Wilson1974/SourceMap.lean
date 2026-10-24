import PhysicsLogic.Logic.Route

/-!
# Wilson 1974 Source Map

This auxiliary module records paper order, provenance, and epistemic status.
The proposition-valued physics is in `PhysicsLogic.Papers.Wilson1974`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wilson1974

open PhysicsLogic.Logic

inductive Atom where
  | latticeConstructionSetup
  | gaugeConstructionCalculation
  | exactGaugeInvariantConstruction
  | transferMatrixSetup
  | transferMatrixCalculation
  | transferMatrixScopeAssessment
  | conditionalTransferMatrixQuantization
  | strongCouplingSetup
  | surfaceExpansionCalculation
  | surfaceFormulaPackage
  | spanningSurfaceExpansion
  | areaLawCalculation
  | areaLawFormulaPackage
  | separatedQuarkLoop
  | vacuumLoopScopeAssessment
  | bindingInterpretationBridge
  | noFreeQuarkConclusion
  | quarkLoopExpansionCalculation
  | stringStructureCalculation
  | qualifiedStringStructure
  | weakCouplingSetup
  | weakCouplingAssessment
  | phaseComparisonBridge
  | meanFieldAssessment
  | qualifiedPhaseConclusion
  | regulatedConfinementCalculation
  | continuumScopeAssessment
  | regulatedOnlyConfinementConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | latticeSetup
  | gaugeCalculation
  | gaugeConclusion
  | transferSetup
  | transferCalculation
  | transferScope
  | transferConclusion
  | strongSetup
  | surfaceCalculation
  | surfaceFormula
  | surfaceConclusion
  | areaCalculation
  | areaFormula
  | separatedLoop
  | vacuumLoopScope
  | bindingBridge
  | confinementConclusion
  | quarkLoopCalculation
  | stringCalculation
  | stringConclusion
  | weakSetup
  | weakAssessment
  | phaseBridge
  | meanFieldAssessment
  | phaseConclusion
  | regulatedCalculation
  | continuumScope
  | continuumConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateLatticeSetup
  | supplyGaugeCalculation
  | deriveGaugeConclusion
  | stateTransferSetup
  | supplyTransferCalculation
  | stateTransferScope
  | deriveTransferConclusion
  | stateStrongSetup
  | supplySurfaceCalculation
  | retainSurfaceFormula
  | deriveSurfaceConclusion
  | supplyAreaCalculation
  | retainAreaFormula
  | stateSeparatedLoop
  | stateVacuumLoopScope
  | supplyBindingBridge
  | deriveConfinementConclusion
  | supplyQuarkLoopCalculation
  | supplyStringCalculation
  | deriveStringConclusion
  | stateWeakSetup
  | supplyWeakAssessment
  | supplyPhaseBridge
  | stateMeanFieldAssessment
  | derivePhaseConclusion
  | supplyRegulatedCalculation
  | stateContinuumScope
  | deriveContinuumConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | latticeGaugeConstruction
  | transferMatrixQuantization
  | strongCouplingSurfaces
  | areaLawConfinement
  | loopSurfaceStringStructure
  | weakCouplingAndPhase
  | continuumScope
deriving DecidableEq, Repr

inductive RouteKind where
  | exactRegulatedGaugeConstruction
  | conditionalHamiltonianConstruction
  | controlledStrongCouplingExpansion
  | areaLawBindingInterpretation
  | qualifiedStringResemblance
  | incompleteWeakCouplingPhaseAssessment
  | regulatedToContinuumLimitation
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "K. G. Wilson, Confinement of Quarks, Physical Review D 10 (1974) 2445-2459"
    locator :=
      "Physical Review D p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .latticeSetup .latticeConstructionSetup .setupPremise
      [originalPaper 2448
        "section IIIA introduces a four-dimensional Euclidean lattice, link fields, lattice gauge transformations, and gauge-covariant quark hopping"],
    paperClaim .gaugeCalculation .gaugeConstructionCalculation .intermediate
      [originalPaper 2449
        "equations (3.4), (3.6), and (3.8) retain the selected link-potential transformation, angular-link rescaling, and oriented plaquette phase"
        .reconstructedStep,
       originalPaper 2449
        "equations (3.7)-(3.12) construct the plaquette action and recover the classical continuum action"
        .reconstructedStep,
       originalPaper 2450
        "equations (3.13)-(3.15) define compact gauge integration and gauge-invariant loop observables without gauge fixing"],
    paperClaim .gaugeConclusion .exactGaugeInvariantConstruction
      .mainConclusion
      [originalPaper 2445
        "the abstract states that finite-spacing lattice quantization preserves exact gauge invariance",
       originalPaper 2449
        "the selected local equations (3.4), (3.6), and (3.8) remain retained inside the finite-spacing gauge conclusion",
       originalPaper 2452
        "equations (3.25)-(3.29) extend the construction to compact non-Abelian gauge groups"],

    paperClaim .transferSetup .transferMatrixSetup .setupPremise
      [originalPaper 2450
        "section IIIB defines Euclidean vacuum expectations and introduces the transfer-matrix construction"],
    paperClaim .transferCalculation .transferMatrixCalculation .intermediate
      [originalPaper 2451
        "equations (3.17)-(3.24) establish Hermiticity and conditionally define H from the logarithm of a transfer-matrix eigenvalue"
        .reconstructedStep],
    paperClaim .transferScope .transferMatrixScopeAssessment .setupPremise
      [originalPaper 2451
        "negative transfer-matrix eigenvalues are identified as an unresolved problem",
       originalPaper 2450
        "Lorentz invariance is absent at finite spacing and can arise only in an a-to-zero limit, if at all"],
    paperClaim .transferConclusion
      .conditionalTransferMatrixQuantization .mainConclusion
      [originalPaper 2451
        "the transfer matrix propagates through imaginary time while the Hamiltonian construction remains conditional on its spectrum"],

    paperClaim .strongSetup .strongCouplingSetup .setupPremise
      [originalPaper 2453
        "section IV selects the computable g-to-infinity strong-coupling regime and expands in inverse powers of g squared"],
    paperClaim .surfaceCalculation .surfaceExpansionCalculation
      .intermediate
      [originalPaper 2454
        "equations (4.3)-(4.5) show that nonzero plaquette terms must form a surface bounded by the loop"
        .reconstructedStep],
    paperClaim .surfaceFormula .surfaceFormulaPackage .intermediate
      [originalPaper 2454
        "the leading numerator is proportional to (g squared)^(-A/a squared), equivalently exponential in the minimal area, with A/a squared the plaquette count"
        .reconstructedStep],
    paperClaim .surfaceConclusion .spanningSurfaceExpansion
      .mainConclusion
      [originalPaper 2454
        "the lowest nonzero inverse-g-squared power is A/a^2, the number of plaquettes in the minimal lattice surface, and the complete expansion sums surfaces with the selected boundary"],

    paperClaim .areaCalculation .areaLawCalculation .intermediate
      [originalPaper 2454
        "the normalized loop average behaves exponentially in enclosed area"
        .reconstructedStep],
    paperClaim .areaFormula .areaLawFormulaPackage .intermediate
      [originalPaper 2455
        "equation (4.7) normalizes the loop by Z and factors the area term, while equation (4.8) is retained as Wilson's expected area-plus-perimeter correction"
        .reconstructedStep],
    paperClaim .separatedLoop .separatedQuarkLoop .setupPremise
      [originalPaper 2447
        "section II identifies widely separated quark and antiquark paths as the configuration needed for isolated final-state quarks"],
    paperClaim .vacuumLoopScope .vacuumLoopScopeAssessment .setupPremise
      [originalPaper 2447
        "the binding discussion assumes that quark vacuum loops are not important",
       originalPaper 2456
        "section VI says neglecting quark vacuum loops is reasonable only for small hopping parameter K"],
    paperClaim .bindingBridge .bindingInterpretationBridge .intermediate
      [originalPaper 2448
        "area suppression of large separated loops moves the quark-antiquark threshold to infinite mass"
        .reconstructedStep],
    paperClaim .confinementConclusion .noFreeQuarkConclusion
      .mainConclusion
      [originalPaper 2445
        "the abstract concludes that in the strong-coupling lattice limit the binding mechanism applies and there are no free quarks",
       originalPaper 2454
        "quark paths do not separate macroscopically under area-law suppression"],

    paperClaim .quarkLoopCalculation .quarkLoopExpansionCalculation
      .intermediate
      [originalPaper 2452
        "expansion of the fermion nearest-neighbor coupling produces closed quark loops"
        .reconstructedStep],
    paperClaim .stringCalculation .stringStructureCalculation .intermediate
      [originalPaper 2455
        "the hopping and strong-coupling expansions combine sums over quark loops with sums over interpolating surfaces"
        .reconstructedStep],
    paperClaim .stringConclusion .qualifiedStringStructure
      .mainConclusion
      [originalPaper 2455
        "the combined expansion has the general structure of hadronic string models, but lattice and continuum surfaces are not quantitatively identified"],

    paperClaim .weakSetup .weakCouplingSetup .setupPremise
      [originalPaper 2455
        "section V selects small coupling and expands the compact action around small plaquette angles"],
    paperClaim .weakAssessment .weakCouplingAssessment .intermediate
      [originalPaper 2456
        "the proposed change of variables and gauge-fixed Gaussian calculation are not carried through; similarity to a free field is stated presumptively"],
    paperClaim .phaseBridge .phaseComparisonBridge .intermediate
      [originalPaper 2446
        "bound strong coupling and unbound weak coupling motivate an intermediate phase transition"
        .reconstructedStep],
    paperClaim .meanFieldAssessment .meanFieldAssessment .setupPremise
      [originalPaper 2456
        "mean-field methods are described as crude and not entirely trustworthy",
       originalPaper 2458
        "the mean-field equation suggests a first-order transition"],
    paperClaim .phaseConclusion .qualifiedPhaseConclusion
      .mainConclusion
      [originalPaper 2446
        "nothing is known about the transition at this stage",
       originalPaper 2458
        "the first-order conclusion remains a mean-field suggestion rather than an established result"],

    paperClaim .regulatedCalculation .regulatedConfinementCalculation
      .intermediate
      [originalPaper 2445
        "the confinement calculation is explicitly performed in the finite-cutoff strong-coupling lattice model"],
    paperClaim .continuumScope .continuumScopeAssessment .setupPremise
      [originalPaper 2445
        "the abstract states that strong coupling lacks Lorentz or Euclidean invariance",
       originalPaper 2450
        "continuum recovery requires the distinct difficult a-to-zero limit",
       originalPaper 2456
        "physical masses below the cutoff require correlation lengths much larger than the lattice spacing"],
    paperClaim .continuumConclusion .regulatedOnlyConfinementConclusion
      .mainConclusion
      [originalPaper 2446
        "the model has a built-in ultraviolet cutoff and is far from covariant in the calculated regime",
       originalPaper 2456
        "the required critical scaling trajectory is posed as a problem rather than derived"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLatticeSetup, premises := [],
      conclusion := .latticeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGaugeCalculation, premises := [],
      conclusion := .gaugeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGaugeConclusion,
      premises := [.latticeSetup, .gaugeCalculation],
      conclusion := .gaugeConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateTransferSetup, premises := [.latticeSetup],
      conclusion := .transferSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTransferCalculation, premises := [],
      conclusion := .transferCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateTransferScope, premises := [],
      conclusion := .transferScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveTransferConclusion,
      premises := [.transferSetup, .transferCalculation, .transferScope],
      conclusion := .transferConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateStrongSetup, premises := [.latticeSetup],
      conclusion := .strongSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplySurfaceCalculation, premises := [],
      conclusion := .surfaceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainSurfaceFormula,
      premises := [.strongSetup, .surfaceCalculation],
      conclusion := .surfaceFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveSurfaceConclusion,
      premises := [.strongSetup, .surfaceCalculation, .surfaceFormula],
      conclusion := .surfaceConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyAreaCalculation, premises := [],
      conclusion := .areaCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainAreaFormula,
      premises := [.strongSetup, .surfaceCalculation, .areaCalculation],
      conclusion := .areaFormula,
      inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .stateSeparatedLoop, premises := [],
      conclusion := .separatedLoop, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateVacuumLoopScope, premises := [],
      conclusion := .vacuumLoopScope, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyBindingBridge, premises := [],
      conclusion := .bindingBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveConfinementConclusion,
      premises :=
        [.strongSetup, .surfaceCalculation, .surfaceFormula,
          .areaCalculation, .areaFormula,
          .separatedLoop, .vacuumLoopScope,
          .bindingBridge],
      conclusion := .confinementConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyQuarkLoopCalculation, premises := [.latticeSetup],
      conclusion := .quarkLoopCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyStringCalculation, premises := [],
      conclusion := .stringCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStringConclusion,
      premises := [.surfaceConclusion, .quarkLoopCalculation,
        .stringCalculation],
      conclusion := .stringConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateWeakSetup, premises := [.latticeSetup],
      conclusion := .weakSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyWeakAssessment, premises := [],
      conclusion := .weakAssessment, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyPhaseBridge, premises := [],
      conclusion := .phaseBridge, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateMeanFieldAssessment, premises := [],
      conclusion := .meanFieldAssessment, inference := .introduce,
      justification := .controlledApproximation },
    { id := .derivePhaseConclusion,
      premises := [.confinementConclusion, .weakSetup, .weakAssessment,
        .phaseBridge, .meanFieldAssessment],
      conclusion := .phaseConclusion,
      inference := .logicalComposition, justification := .authorExpectation },

    { id := .supplyRegulatedCalculation,
      premises := [.confinementConclusion],
      conclusion := .regulatedCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateContinuumScope, premises := [],
      conclusion := .continuumScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveContinuumConclusion,
      premises := [.regulatedCalculation, .continuumScope],
      conclusion := .continuumConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateLatticeSetup =>
      [originalPaper 2448 "introduce the finite Euclidean lattice"]
  | .supplyGaugeCalculation =>
      [originalPaper 2449 "derive the finite-spacing invariant action"
        .reconstructedStep]
  | .deriveGaugeConclusion =>
      [originalPaper 2450 "retain exact gauge invariance and compact integration"]
  | .stateTransferSetup =>
      [originalPaper 2450 "introduce the transfer matrix"]
  | .supplyTransferCalculation =>
      [originalPaper 2451 "derive equations (3.17)-(3.24)"
        .reconstructedStep]
  | .stateTransferScope =>
      [originalPaper 2451 "record the unresolved spectrum issue"]
  | .deriveTransferConclusion =>
      [originalPaper 2451 "state the conditional Hamiltonian interpretation"]
  | .stateStrongSetup =>
      [originalPaper 2453 "select the strong-coupling expansion"]
  | .supplySurfaceCalculation =>
      [originalPaper 2454 "solve the link-integration cancellation condition"
        .reconstructedStep]
  | .retainSurfaceFormula =>
      [originalPaper 2454
        "retain the selected leading inverse-coupling area formula from the exact strong setup and surface calculation"]
  | .deriveSurfaceConclusion =>
      [originalPaper 2454
        "identify the A/a^2 plaquette count as the leading inverse-coupling power and retain the surface sum"]
  | .supplyAreaCalculation =>
      [originalPaper 2454 "convert the leading power to exponential area decay"
        .reconstructedStep]
  | .retainAreaFormula =>
      [originalPaper 2455
        "retain equations (4.7)-(4.8), with the correction expansion still marked as an author expectation"]
  | .stateSeparatedLoop =>
      [originalPaper 2447 "identify the separated-quark loop test"]
  | .stateVacuumLoopScope =>
      [originalPaper 2447 "retain the neglected-vacuum-loop assumption",
       originalPaper 2456 "scope that neglect to small hopping parameter K"]
  | .supplyBindingBridge =>
      [originalPaper 2448 "interpret area suppression as an infinite threshold"
        .reconstructedStep]
  | .deriveConfinementConclusion =>
      [originalPaper 2454 "conclude that quark paths cannot separate macroscopically"]
  | .supplyQuarkLoopCalculation =>
      [originalPaper 2452 "expand fermion hopping into closed loops"
        .reconstructedStep]
  | .supplyStringCalculation =>
      [originalPaper 2455 "combine the loop and surface expansions"
        .reconstructedStep]
  | .deriveStringConclusion =>
      [originalPaper 2455 "retain structural resemblance without continuum identification"]
  | .stateWeakSetup =>
      [originalPaper 2455 "select small coupling"]
  | .supplyWeakAssessment =>
      [originalPaper 2456 "leave the weak-coupling calculation incomplete"]
  | .supplyPhaseBridge =>
      [originalPaper 2446 "infer an expected transition between unlike phases"
        .reconstructedStep]
  | .stateMeanFieldAssessment =>
      [originalPaper 2456 "state the limitations of mean field",
       originalPaper 2458 "record its first-order suggestion"]
  | .derivePhaseConclusion =>
      [originalPaper 2458 "retain only the qualified transition claim"]
  | .supplyRegulatedCalculation =>
      [originalPaper 2445 "scope confinement to finite-spacing strong coupling"]
  | .stateContinuumScope =>
      [originalPaper 2450 "separate finite spacing from continuum recovery",
       originalPaper 2456 "require a large correlation length"]
  | .deriveContinuumConclusion =>
      [originalPaper 2446 "do not promote the regulated result to a covariant continuum theory"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def latticeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .latticeGaugeConstruction,
    kind := .exactRegulatedGaugeConstruction,
    dependsOn := [],
    steps := [.stateLatticeSetup, .supplyGaugeCalculation,
      .deriveGaugeConclusion],
    outputs := [.latticeSetup, .gaugeConclusion] }

def transferRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transferMatrixQuantization,
    kind := .conditionalHamiltonianConstruction,
    dependsOn := [.latticeGaugeConstruction],
    steps := [.stateTransferSetup, .supplyTransferCalculation,
      .stateTransferScope, .deriveTransferConclusion],
    outputs := [.transferConclusion] }

def surfaceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .strongCouplingSurfaces,
    kind := .controlledStrongCouplingExpansion,
    dependsOn := [.latticeGaugeConstruction],
    steps := [.stateStrongSetup, .supplySurfaceCalculation,
      .retainSurfaceFormula, .deriveSurfaceConclusion],
    outputs :=
      [.strongSetup, .surfaceCalculation, .surfaceFormula,
        .surfaceConclusion] }

def confinementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .areaLawConfinement,
    kind := .areaLawBindingInterpretation,
    dependsOn := [.strongCouplingSurfaces],
    steps := [.supplyAreaCalculation, .retainAreaFormula,
      .stateSeparatedLoop,
      .stateVacuumLoopScope, .supplyBindingBridge,
      .deriveConfinementConclusion],
    outputs := [.areaFormula, .confinementConclusion] }

def stringRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .loopSurfaceStringStructure,
    kind := .qualifiedStringResemblance,
    dependsOn := [.latticeGaugeConstruction, .strongCouplingSurfaces],
    steps := [.supplyQuarkLoopCalculation, .supplyStringCalculation,
      .deriveStringConclusion],
    outputs := [.stringConclusion] }

def phaseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .weakCouplingAndPhase,
    kind := .incompleteWeakCouplingPhaseAssessment,
    dependsOn := [.latticeGaugeConstruction, .areaLawConfinement],
    steps := [.stateWeakSetup, .supplyWeakAssessment,
      .supplyPhaseBridge, .stateMeanFieldAssessment,
      .derivePhaseConclusion],
    outputs := [.phaseConclusion] }

def continuumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .continuumScope,
    kind := .regulatedToContinuumLimitation,
    dependsOn := [.areaLawConfinement],
    steps := [.supplyRegulatedCalculation, .stateContinuumScope,
      .deriveContinuumConclusion],
    outputs := [.continuumConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [latticeRoute, transferRoute, surfaceRoute, confinementRoute,
    stringRoute, phaseRoute, continuumRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Wilson's 1974 lattice confinement argument"
    sources :=
      [originalPaper 2445 "complete original article, pp. 2445-2459"]
    claims := claims
    steps := steps
    mainConclusion := .continuumConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    latticeRoute.dependsOn = [] ∧
      transferRoute.dependsOn = [.latticeGaugeConstruction] ∧
      surfaceRoute.dependsOn = [.latticeGaugeConstruction] ∧
      confinementRoute.dependsOn = [.strongCouplingSurfaces] ∧
      stringRoute.dependsOn =
        [.latticeGaugeConstruction, .strongCouplingSurfaces] ∧
      phaseRoute.dependsOn =
        [.latticeGaugeConstruction, .areaLawConfinement] ∧
      continuumRoute.dependsOn = [.areaLawConfinement] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds latticeRoute = [] ∧
      routedArgument.routeDependencyIds transferRoute =
        [.latticeGaugeConstruction] ∧
      routedArgument.routeDependencyIds surfaceRoute =
        [.latticeGaugeConstruction] ∧
      routedArgument.routeDependencyIds confinementRoute =
        [.strongCouplingSurfaces, .latticeGaugeConstruction] ∧
      routedArgument.routeDependencyIds stringRoute =
        [.latticeGaugeConstruction, .strongCouplingSurfaces] ∧
      routedArgument.routeDependencyIds phaseRoute =
        [.latticeGaugeConstruction, .areaLawConfinement,
          .strongCouplingSurfaces] ∧
      routedArgument.routeDependencyIds continuumRoute =
        [.areaLawConfinement, .strongCouplingSurfaces,
          .latticeGaugeConstruction] := by
  decide

theorem local_setups_consume_only_selected_lattice_context :
    argument.stepRule? .stateLatticeSetup =
        some ([], .latticeSetup) ∧
      argument.stepRule? .stateTransferSetup =
        some ([.latticeSetup], .transferSetup) ∧
      argument.stepRule? .stateTransferScope =
        some ([], .transferScope) ∧
      argument.stepRule? .stateStrongSetup =
        some ([.latticeSetup], .strongSetup) ∧
      argument.stepRule? .stateSeparatedLoop =
        some ([], .separatedLoop) ∧
      argument.stepRule? .stateVacuumLoopScope =
        some ([], .vacuumLoopScope) ∧
      argument.stepRule? .stateWeakSetup =
        some ([.latticeSetup], .weakSetup) ∧
      argument.stepRule? .stateMeanFieldAssessment =
        some ([], .meanFieldAssessment) ∧
      argument.stepRule? .stateContinuumScope =
        some ([], .continuumScope) := by
  decide

theorem calculation_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyGaugeCalculation =
        some ([], .gaugeCalculation) ∧
      argument.stepRule? .supplyTransferCalculation =
        some ([], .transferCalculation) ∧
      argument.stepRule? .supplySurfaceCalculation =
        some ([], .surfaceCalculation) ∧
      argument.stepRule? .supplyAreaCalculation =
        some ([], .areaCalculation) ∧
      argument.stepRule? .supplyBindingBridge =
        some ([], .bindingBridge) ∧
      argument.stepRule? .supplyStringCalculation =
        some ([], .stringCalculation) ∧
      argument.stepRule? .supplyWeakAssessment =
        some ([], .weakAssessment) ∧
      argument.stepRule? .supplyPhaseBridge =
        some ([], .phaseBridge) := by
  decide

theorem formula_packages_are_retained_from_exact_stage_inputs :
    argument.stepRule? .retainSurfaceFormula =
        some ([.strongSetup, .surfaceCalculation], .surfaceFormula) ∧
      argument.stepRule? .retainAreaFormula =
        some ([.strongSetup, .surfaceCalculation, .areaCalculation],
          .areaFormula) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveGaugeConclusion =
        some ([.latticeSetup, .gaugeCalculation], .gaugeConclusion) ∧
      argument.stepRule? .deriveTransferConclusion =
        some ([.transferSetup, .transferCalculation, .transferScope],
          .transferConclusion) ∧
      argument.stepRule? .deriveSurfaceConclusion =
        some ([.strongSetup, .surfaceCalculation, .surfaceFormula],
          .surfaceConclusion) ∧
      argument.stepRule? .deriveConfinementConclusion =
        some ([.strongSetup, .surfaceCalculation, .surfaceFormula,
          .areaCalculation, .areaFormula, .separatedLoop,
          .vacuumLoopScope, .bindingBridge],
          .confinementConclusion) ∧
      argument.stepRule? .deriveStringConclusion =
        some ([.surfaceConclusion, .quarkLoopCalculation,
          .stringCalculation], .stringConclusion) ∧
      argument.stepRule? .derivePhaseConclusion =
        some ([.confinementConclusion, .weakSetup, .weakAssessment,
          .phaseBridge, .meanFieldAssessment], .phaseConclusion) ∧
      argument.stepRule? .deriveContinuumConclusion =
        some ([.regulatedCalculation, .continuumScope],
          .continuumConclusion) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .transferConclusion .stateLatticeSetup ∧
      argument.ClaimReliesOnStep
        .surfaceConclusion .stateLatticeSetup ∧
      argument.ClaimReliesOnStep
        .surfaceConclusion .retainSurfaceFormula ∧
      argument.ClaimReliesOnStep
        .confinementConclusion .stateStrongSetup ∧
      argument.ClaimReliesOnStep
        .confinementConclusion .supplySurfaceCalculation ∧
      argument.ClaimReliesOnStep
        .confinementConclusion .retainSurfaceFormula ∧
      argument.ClaimReliesOnStep
        .confinementConclusion .retainAreaFormula ∧
      argument.ClaimReliesOnStep
        .stringConclusion .deriveSurfaceConclusion ∧
      argument.ClaimReliesOnStep
        .phaseConclusion .deriveConfinementConclusion ∧
      argument.ClaimReliesOnStep
        .continuumConclusion .deriveConfinementConclusion := by
  decide

theorem confinement_retains_strong_coupling_approximation :
    argument.ClaimReliesOnJustification
      .confinementConclusion .controlledApproximation := by decide

theorem confinement_retains_small_hopping_vacuum_loop_scope :
    argument.ClaimReliesOnStep
        .confinementConclusion .stateVacuumLoopScope ∧
      argument.ClaimReliesOnJustification
        .confinementConclusion .controlledApproximation := by
  decide

theorem confinement_retains_expected_correction_status :
    argument.ClaimReliesOnJustification
      .confinementConclusion .authorExpectation := by decide

theorem phase_order_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .phaseConclusion .authorExpectation := by decide

theorem continuum_result_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .continuumConclusion .openObligation := by decide

theorem string_claim_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .stringConclusion .interpretiveInference := by decide

end PhysicsLogic.Papers.Wilson1974
