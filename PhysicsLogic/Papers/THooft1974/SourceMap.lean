import PhysicsLogic.Logic.Route

/-!
# 't Hooft 1974 Source Map

This file records provenance and paper order for the semantic formalization in
`PhysicsLogic.Papers.THooft1974`. It is auxiliary audit data, not the physics
formalization itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.THooft1974

open PhysicsLogic.Logic

inductive Atom where
  | gaugeInvariantCountingSetup
  | indexLineCalculation
  | indexCountingResult
  | universalIndexSurfaceCalculation
  | universalTopologicalWeightCalculation
  | topologicalWeightSourceFormula
  | topologicalClassification
  | largeRankTrajectory
  | rankIndexedFamilyVaries
  | hadronicObservableAvailable
  | nonleadingHadronicContributionWitness
  | selectedLeadingDiagramSetup
  | planarDominanceCalculation
  | sharedAsymptoticOrganization
  | selectedPlanarLeadingResult
  | meshPartitionedSurface
  | dualComparisonCalculation
  | conditionalDualComparison
  | lightConeLocalSetup
  | lightConeBlockCalculation
  | planarBlockSurfaceRepresentation
  | hamiltonianPartsSetup
  | hamiltonianReconstructionCalculation
  | planarHamiltonianEstablished
  | quarkAntiquarkSector
  | bindingInterpretationBridge
  | programScopeAssessment
  | conditionalBindingConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | countingSetup
  | indexCalculation
  | indexResult
  | surfaceCalculation
  | weightCalculation
  | topologicalWeightSourceFormula
  | topologyClassification
  | rankTrajectory
  | familyVariation
  | observableAvailable
  | nonleadingWitness
  | leadingSetup
  | dominanceCalculation
  | asymptoticOrganization
  | planarLeadingResult
  | meshSurface
  | dualCalculation
  | dualComparison
  | lightConeSetup
  | lightConeCalculation
  | blockRepresentation
  | hamiltonianSetup
  | hamiltonianCalculation
  | hamiltonianEstablished
  | quarkSector
  | bindingBridge
  | scopeAssessment
  | bindingConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateCountingSetup
  | supplyIndexCalculation
  | deriveIndexResult
  | supplySurfaceCalculation
  | supplyWeightCalculation
  | retainTopologicalWeightSourceFormula
  | deriveTopologyClassification
  | stateRankTrajectory
  | stateRankFamilyVariation
  | stateHadronicObservable
  | stateNonleadingContribution
  | stateLeadingSetup
  | supplyDominanceCalculation
  | deriveAsymptoticOrganization
  | derivePlanarLeadingResult
  | stateMeshSurface
  | supplyDualCalculation
  | deriveDualComparison
  | stateLightConeSetup
  | supplyLightConeCalculation
  | deriveBlockRepresentation
  | stateHamiltonianSetup
  | supplyHamiltonianCalculation
  | establishPlanarHamiltonian
  | stateQuarkSector
  | stateBindingBridge
  | stateScopeAssessment
  | deriveConditionalBinding
deriving DecidableEq, Repr

inductive RouteId where
  | indexCounting
  | topologicalRankCounting
  | planarLargeRankDominance
  | dualStringComparison
  | lightConeSurfaceRepresentation
  | planarHamiltonian
  | bindingAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | gaugeInvariantColorCounting
  | eulerCharacteristicExpansion
  | planarLeadingOrder
  | conditionalWorldsheetAnalogy
  | lightConeGaussianization
  | hamiltonianReconstruction
  | conditionalConfinementCriterion
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "G. 't Hooft, A Planar Diagram Theory for Strong Interactions, Nuclear Physics B 72 (1974) 461-473"
    locator := locator, relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Nuclear Physics B72 p. " ++ toString number ++ ": " ++ description)
    relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Nuclear Physics B72 " ++ pages ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .countingSetup .gaugeInvariantCountingSetup .setupPremise
      [page 464 "only gauge-invariant quantities are observable and sources couple to gauge-invariant currents"],
    paperClaim .indexCalculation .indexLineCalculation .intermediate
      [page 464 "index lines continue through a gauge-invariant source and closed index loops contribute a factor N" .reconstructedStep],
    paperClaim .indexResult .indexCountingResult .intermediate
      [page 464 "gauge-invariant source diagrams support color-index counting"],
    paperClaim .surfaceCalculation .universalIndexSurfaceCalculation .intermediate
      [page 465 "attach surfaces to index and quark loops and apply the Euler relation" .reconstructedStep],
    paperClaim .weightCalculation .universalTopologicalWeightCalculation .intermediate
      [page 465 "equations (3.2)-(3.6) rewrite each connected diagram weight by handles and quark loops" .reconstructedStep],
    paperClaim .topologicalWeightSourceFormula
      .topologicalWeightSourceFormula .intermediate
      [page 465
        "equations (3.2)-(3.7) retain the raw g and N powers, dot count, Euler relation, topological weight, and pointwise fixed g-squared-N combination; the limit clauses remain in the rank trajectory"
        .directStatement],
    paperClaim .topologyClassification .topologicalClassification .mainConclusion
      [page 465 "diagram rank power is N raised to 2 minus twice the handle number minus the quark-loop number"],
    paperClaim .rankTrajectory .largeRankTrajectory .setupPremise
      [page 465 "equation (3.7) takes N to infinity and g to zero with g squared N fixed"],
    paperClaim .familyVariation .rankIndexedFamilyVaries .setupPremise
      [page 462 "the color group U(N) is formulated with arbitrary N"
        .reconstructedStep,
       page 465 "equation (3.7) varies N toward infinity"
        .reconstructedStep],
    paperClaim .observableAvailable .hadronicObservableAvailable .setupPremise
      [page 464
        "color-blind measurements are represented by gauge-invariant source functions"
        .reconstructedStep],
    paperClaim .nonleadingWitness .nonleadingHadronicContributionWitness
      .setupPremise
      [page 466
        "figure 4(b) exhibits a wormhole diagram suppressed by 1/N squared"
        .reconstructedStep],
    paperClaim .leadingSetup .selectedLeadingDiagramSetup .setupPremise
      [page 464 "selected connected hadronic diagram has a gauge-invariant quark source and contributes to the observable"],
    paperClaim .dominanceCalculation .planarDominanceCalculation .intermediate
      [page 465 "maximal rank power selects zero handles and one quark boundary" .reconstructedStep,
       page 466
        "figure 4(a) exhibits the one-over-N fermion-loop correction and figure 4(b) the one-over-N-squared wormhole correction"
        .reconstructedStep],
    paperClaim .asymptoticOrganization .sharedAsymptoticOrganization
      .intermediate
      [pageRange "pp. 465-466"
        "along the fixed-g-squared-N trajectory, the varying rank family contains an actual nonplanar diagram and suppresses selected nonplanar classes by inverse powers of N, without a convergence claim"
        .reconstructedStep],
    paperClaim .planarLeadingResult .selectedPlanarLeadingResult .mainConclusion
      [page 465 "planar diagrams with the quark line at the edge dominate the selected hadronic sector"],
    paperClaim .meshSurface .meshPartitionedSurface .setupPremise
      [page 470 "the planar diagram becomes a surface partitioned into propagator blocks"],
    paperClaim .dualCalculation .dualComparisonCalculation .intermediate
      [page 466 "powers of 1/N have dual-model topology while a string approximation requires an additional dynamical limit" .reconstructedStep],
    paperClaim .dualComparison .conditionalDualComparison .mainConclusion
      [page 466 "1/N corresponds to the dual coupling; page 471 keeps the continuum string only conditional"],
    paperClaim .lightConeSetup .lightConeLocalSetup .setupPremise
      [page 467 "choose light-cone coordinates with adjacent positive-momentum external lines"],
    paperClaim .lightConeCalculation .lightConeBlockCalculation .intermediate
      [page 468 "Fourier transform propagators and use their step functions and Gaussian transverse dependence" .reconstructedStep],
    paperClaim .blockRepresentation .planarBlockSurfaceRepresentation .mainConclusion
      [page 470 "propagators are blocks, loops and vertices become orthogonal lines, and the remaining sum equals the planar-diagram sum"],
    paperClaim .hamiltonianSetup .hamiltonianPartsSetup .setupPremise
      [page 471 "define a planar state space and split the Hamiltonian into free and interaction parts"],
    paperClaim .hamiltonianCalculation .hamiltonianReconstructionCalculation .intermediate
      [page 471 "equations (6.2)-(6.6) reconstruct propagators and creation-annihilation vertices" .reconstructedStep],
    paperClaim .hamiltonianEstablished .planarHamiltonianEstablished .mainConclusion
      [page 472 "the Hamiltonian evolution reproduces exactly the planar Feynman rules"],
    paperClaim .quarkSector .quarkAntiquarkSector .setupPremise
      [page 472 "apply the analogous Hamiltonian to the quark-antiquark sector"],
    paperClaim .bindingBridge .bindingInterpretationBridge .intermediate
      [page 472 "a discrete interacting spectrum is the criterion for inseparable quarks" .reconstructedStep],
    paperClaim .scopeAssessment .programScopeAssessment .setupPremise
      [page 467 "bare-coupling perturbation does not describe the spectrum",
       page 473 "the bound-quark theory remains unsatisfactory and the baryon expansion is extremely delicate"],
    paperClaim .bindingConclusion .conditionalBindingConclusion .mainConclusion
      [page 473 "only if the Hamiltonian eigenstates form a discrete spectrum do the particles condense into a string that binds quarks"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateCountingSetup, premises := [], conclusion := .countingSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyIndexCalculation, premises := [],
      conclusion := .indexCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIndexResult,
      premises := [.countingSetup, .indexCalculation],
      conclusion := .indexResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplySurfaceCalculation, premises := [],
      conclusion := .surfaceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyWeightCalculation, premises := [],
      conclusion := .weightCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainTopologicalWeightSourceFormula,
      premises := [.weightCalculation],
      conclusion := .topologicalWeightSourceFormula,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveTopologyClassification,
      premises := [.surfaceCalculation, .topologicalWeightSourceFormula],
      conclusion := .topologyClassification,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateRankTrajectory, premises := [],
      conclusion := .rankTrajectory, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateRankFamilyVariation, premises := [],
      conclusion := .familyVariation, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateHadronicObservable, premises := [],
      conclusion := .observableAvailable, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateNonleadingContribution, premises := [],
      conclusion := .nonleadingWitness, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateLeadingSetup, premises := [],
      conclusion := .leadingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDominanceCalculation, premises := [],
      conclusion := .dominanceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAsymptoticOrganization,
      premises := [.topologyClassification, .rankTrajectory,
        .familyVariation, .observableAvailable, .nonleadingWitness,
        .dominanceCalculation],
      conclusion := .asymptoticOrganization,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .derivePlanarLeadingResult,
      premises := [.topologyClassification, .rankTrajectory, .leadingSetup,
        .dominanceCalculation],
      conclusion := .planarLeadingResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateMeshSurface, premises := [],
      conclusion := .meshSurface, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyDualCalculation, premises := [],
      conclusion := .dualCalculation, inference := .computation,
      justification := .interpretiveInference },
    { id := .deriveDualComparison,
      premises := [.topologyClassification, .meshSurface, .dualCalculation],
      conclusion := .dualComparison,
      inference := .logicalComposition, justification := .interpretiveInference },
    { id := .stateLightConeSetup,
      premises := [],
      conclusion := .lightConeSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyLightConeCalculation, premises := [],
      conclusion := .lightConeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBlockRepresentation,
      premises := [.planarLeadingResult, .lightConeSetup,
        .lightConeCalculation],
      conclusion := .blockRepresentation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateHamiltonianSetup,
      premises := [],
      conclusion := .hamiltonianSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyHamiltonianCalculation, premises := [],
      conclusion := .hamiltonianCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishPlanarHamiltonian,
      premises := [.blockRepresentation, .hamiltonianSetup,
        .hamiltonianCalculation],
      conclusion := .hamiltonianEstablished,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateQuarkSector, premises := [],
      conclusion := .quarkSector, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateBindingBridge, premises := [],
      conclusion := .bindingBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .deriveConditionalBinding,
      premises := [.hamiltonianEstablished, .quarkSector, .bindingBridge,
        .scopeAssessment],
      conclusion := .bindingConclusion,
      inference := .logicalComposition, justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateCountingSetup =>
      [page 464 "select gauge-invariant color-blind source data" .reconstructedStep]
  | .supplyIndexCalculation =>
      [page 464 "continue index lines and count closed loops" .reconstructedStep]
  | .deriveIndexResult =>
      [page 464 "obtain the source-level index-counting result" .reconstructedStep]
  | .supplySurfaceCalculation =>
      [page 465 "construct the two-dimensional index surface and use Euler's theorem" .reconstructedStep]
  | .supplyWeightCalculation =>
      [page 465 "rewrite equation (3.4) as equation (3.6)" .reconstructedStep]
  | .retainTopologicalWeightSourceFormula =>
      [page 465
        "retain the pointwise formula content of equations (3.2)-(3.7) before projecting the topological rank exponent"
        .directStatement]
  | .deriveTopologyClassification =>
      [page 465 "classify all connected source diagrams by handles and quark loops" .reconstructedStep]
  | .stateRankTrajectory =>
      [page 465 "impose equation (3.7)" .reconstructedStep]
  | .stateRankFamilyVariation =>
      [pageRange "pp. 462 and 465"
        "retain the genuinely varying U(N) theory family" .reconstructedStep]
  | .stateHadronicObservable =>
      [page 464
        "select the color-blind gauge-invariant source sector" .reconstructedStep]
  | .stateNonleadingContribution =>
      [page 466
        "retain the nonplanar wormhole diagram from figure 4(b)" .reconstructedStep]
  | .stateLeadingSetup =>
      [page 464 "select a connected diagram contributing to the hadronic source sector" .reconstructedStep]
  | .supplyDominanceCalculation =>
      [pageRange "pp. 465-466"
        "maximize the rank exponent and retain the two explicit higher-order correction classes"
        .reconstructedStep]
  | .deriveAsymptoticOrganization =>
      [pageRange "pp. 465-466"
        "derive fixed-rescaled-coupling sector-scoped asymptotic organization while withholding summed convergence"
        .reconstructedStep]
  | .derivePlanarLeadingResult =>
      [page 465 "conclude planar one-boundary dominance" .reconstructedStep]
  | .stateMeshSurface =>
      [page 470 "retain the partitioned planar surface" .reconstructedStep]
  | .supplyDualCalculation =>
      [page 466 "compare 1/N topology with the dual coupling",
       page 471 "retain the missing mesh-to-continuum calculation" .reconstructedStep]
  | .deriveDualComparison =>
      [page 471 "make the string approximation conditional on the missing bridge" .reconstructedStep]
  | .stateLightConeSetup =>
      [page 467 "choose the light-cone parametrization" .reconstructedStep]
  | .supplyLightConeCalculation =>
      [page 468 "evaluate the mixed-representation propagator" .reconstructedStep]
  | .deriveBlockRepresentation =>
      [page 470 "identify the fixed-width block surface and Gaussian integrals" .reconstructedStep]
  | .stateHamiltonianSetup =>
      [page 471 "define the planar Hilbert-space states and H equals H0 plus H1" .reconstructedStep]
  | .supplyHamiltonianCalculation =>
      [page 472 "check the propagator and interaction factors" .reconstructedStep]
  | .establishPlanarHamiltonian =>
      [page 472 "recover exactly the planar Feynman rules" .reconstructedStep]
  | .stateQuarkSector =>
      [page 472 "specialize the analogous Hamiltonian to a quark-antiquark pair" .reconstructedStep]
  | .stateBindingBridge =>
      [page 472 "interpret spectral discreteness as quark binding" .reconstructedStep]
  | .stateScopeAssessment =>
      [page 473 "retain the unresolved spectrum and delicate baryon expansion" .reconstructedStep]
  | .deriveConditionalBinding =>
      [page 473 "state the conditional string-condensation criterion" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def indexCountingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .indexCounting, kind := .gaugeInvariantColorCounting,
    dependsOn := [],
    steps := [.stateCountingSetup, .supplyIndexCalculation,
      .deriveIndexResult],
    outputs := [.countingSetup, .indexResult] }

def topologyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .topologicalRankCounting, kind := .eulerCharacteristicExpansion,
    dependsOn := [],
    steps := [.supplySurfaceCalculation, .supplyWeightCalculation,
      .retainTopologicalWeightSourceFormula, .deriveTopologyClassification],
    outputs := [.topologicalWeightSourceFormula, .topologyClassification] }

def planarRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .planarLargeRankDominance, kind := .planarLeadingOrder,
    dependsOn := [.topologicalRankCounting],
    steps := [.stateRankTrajectory, .stateRankFamilyVariation,
      .stateHadronicObservable, .stateNonleadingContribution,
      .stateLeadingSetup, .supplyDominanceCalculation,
      .deriveAsymptoticOrganization, .derivePlanarLeadingResult],
    outputs := [.asymptoticOrganization, .planarLeadingResult] }

def dualRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dualStringComparison, kind := .conditionalWorldsheetAnalogy,
    dependsOn := [.topologicalRankCounting],
    steps := [.stateMeshSurface, .supplyDualCalculation,
      .deriveDualComparison],
    outputs := [.dualComparison] }

def lightConeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lightConeSurfaceRepresentation, kind := .lightConeGaussianization,
    dependsOn := [.planarLargeRankDominance],
    steps := [.stateLightConeSetup, .supplyLightConeCalculation,
      .deriveBlockRepresentation],
    outputs := [.blockRepresentation] }

def hamiltonianRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .planarHamiltonian, kind := .hamiltonianReconstruction,
    dependsOn := [.lightConeSurfaceRepresentation],
    steps := [.stateHamiltonianSetup, .supplyHamiltonianCalculation,
      .establishPlanarHamiltonian],
    outputs := [.hamiltonianEstablished] }

def bindingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bindingAndScope, kind := .conditionalConfinementCriterion,
    dependsOn := [.planarHamiltonian],
    steps := [.stateQuarkSector, .stateBindingBridge,
      .stateScopeAssessment, .deriveConditionalBinding],
    outputs := [.bindingConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [indexCountingRoute, topologyRoute, planarRoute, dualRoute,
    lightConeRoute, hamiltonianRoute, bindingRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "'t Hooft planar diagram argument",
    sources := [originalPaper "complete article, pp. 461-473" .directStatement],
    claims := claims, steps := steps, mainConclusion := .bindingConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    indexCountingRoute.dependsOn = [] ∧
      topologyRoute.dependsOn = [] ∧
        planarRoute.dependsOn = [.topologicalRankCounting] ∧
          dualRoute.dependsOn = [.topologicalRankCounting] ∧
            lightConeRoute.dependsOn = [.planarLargeRankDominance] ∧
              hamiltonianRoute.dependsOn =
                [.lightConeSurfaceRepresentation] ∧
                bindingRoute.dependsOn = [.planarHamiltonian] := by
  native_decide

def localSourceContractSteps : List (StepId × ClaimId) :=
  [(.stateCountingSetup, .countingSetup),
   (.supplyIndexCalculation, .indexCalculation),
   (.supplySurfaceCalculation, .surfaceCalculation),
   (.supplyWeightCalculation, .weightCalculation),
   (.stateRankTrajectory, .rankTrajectory),
   (.stateRankFamilyVariation, .familyVariation),
   (.stateHadronicObservable, .observableAvailable),
   (.stateNonleadingContribution, .nonleadingWitness),
   (.stateLeadingSetup, .leadingSetup),
   (.supplyDominanceCalculation, .dominanceCalculation),
   (.stateMeshSurface, .meshSurface),
   (.supplyDualCalculation, .dualCalculation),
   (.stateLightConeSetup, .lightConeSetup),
   (.supplyLightConeCalculation, .lightConeCalculation),
   (.stateHamiltonianSetup, .hamiltonianSetup),
   (.supplyHamiltonianCalculation, .hamiltonianCalculation),
   (.stateQuarkSector, .quarkSector),
   (.stateBindingBridge, .bindingBridge),
   (.stateScopeAssessment, .scopeAssessment)]

def isIndependentLocalSourceContract : StepId × ClaimId → Bool
  | (stepId, claimId) =>
      match argument.stepRule? stepId with
      | some ([], conclusion) => decide (conclusion = claimId)
      | _ => false

theorem local_source_contracts_are_independent_hypotheses :
    localSourceContractSteps.all
      isIndependentLocalSourceContract = true := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveIndexResult =
        some ([.countingSetup, .indexCalculation], .indexResult) ∧
      argument.stepRule? .deriveTopologyClassification =
        some ([.surfaceCalculation, .topologicalWeightSourceFormula],
          .topologyClassification) ∧
        argument.stepRule? .retainTopologicalWeightSourceFormula =
          some ([.weightCalculation], .topologicalWeightSourceFormula) ∧
        argument.stepRule? .deriveAsymptoticOrganization =
          some ([.topologyClassification, .rankTrajectory,
            .familyVariation, .observableAvailable, .nonleadingWitness,
            .dominanceCalculation], .asymptoticOrganization) ∧
          argument.stepRule? .derivePlanarLeadingResult =
            some ([.topologyClassification, .rankTrajectory,
              .leadingSetup, .dominanceCalculation],
              .planarLeadingResult) ∧
            argument.stepRule? .deriveDualComparison =
              some ([.topologyClassification, .meshSurface,
                .dualCalculation], .dualComparison) ∧
              argument.stepRule? .deriveBlockRepresentation =
                some ([.planarLeadingResult, .lightConeSetup,
                  .lightConeCalculation], .blockRepresentation) ∧
                argument.stepRule? .establishPlanarHamiltonian =
                  some ([.blockRepresentation, .hamiltonianSetup,
                    .hamiltonianCalculation], .hamiltonianEstablished) ∧
                  argument.stepRule? .deriveConditionalBinding =
                    some ([.hamiltonianEstablished, .quarkSector,
                      .bindingBridge, .scopeAssessment],
                      .bindingConclusion) := by
  native_decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .stateLightConeSetup =
        some ([], .lightConeSetup) ∧
      argument.stepRule? .stateHamiltonianSetup =
        some ([], .hamiltonianSetup) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .topologyClassification .retainTopologicalWeightSourceFormula ∧
      argument.ClaimReliesOnStep
        .asymptoticOrganization .deriveTopologyClassification ∧
      argument.ClaimReliesOnStep
        .planarLeadingResult .deriveTopologyClassification ∧
        argument.ClaimReliesOnStep
          .dualComparison .deriveTopologyClassification ∧
          argument.ClaimReliesOnStep
        .blockRepresentation .derivePlanarLeadingResult ∧
      argument.ClaimReliesOnStep
        .hamiltonianEstablished .deriveBlockRepresentation ∧
      argument.ClaimReliesOnStep
        .bindingConclusion .establishPlanarHamiltonian := by
  decide

theorem topology_route_exposes_topological_weight_source_formula :
    topologyRoute.outputs.contains .topologicalWeightSourceFormula = true ∧
      argument.stepRule? .retainTopologicalWeightSourceFormula =
        some ([.weightCalculation], .topologicalWeightSourceFormula) ∧
      argument.stepRule? .deriveTopologyClassification =
        some ([.surfaceCalculation, .topologicalWeightSourceFormula],
          .topologyClassification) := by
  native_decide

theorem string_approximation_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .dualComparison .interpretiveInference := by decide

theorem unresolved_bound_state_spectrum_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .bindingConclusion .openObligation := by decide

end PhysicsLogic.Papers.THooft1974
