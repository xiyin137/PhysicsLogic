import PhysicsLogic.Logic.Route

/-!
# Adler 1969 Source Map

This auxiliary module records provenance, paper order, and epistemic status.
The proposition-valued physics is in `PhysicsLogic.Papers.Adler1969`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Adler1969

open PhysicsLogic.Logic

inductive Atom where
  | perturbativeSetup
  | formalIdentityCalculation
  | triangleLoopCalculation
  | triangleDivergenceBridge
  | equationThirtyFormula
  | establishedTriangleAnomaly
  | prescriptionRequirements
  | prescriptionUniquenessCalculation
  | anomalyRemovalTradeoff
  | establishedPrescriptionUniqueness
  | renormalizationSetup
  | divergenceRenormalizationCalculation
  | vertexRenormalizationCalculation
  | renormalizationResult
  | neutrinoScatteringSetup
  | neutrinoScatteringLoopCalculation
  | neutrinoScatteringDivergence
  | leptonDifferenceCancellationCalculation
  | anomalyCancellationResult
  | masslessSymmetrySetup
  | masslessReductionCalculation
  | masslessAnomalyResult
  | anomalyIdentification
  | sharedQuantumCurrentAnomaly
  | modifiedGeneratorCalculation
  | modifiedGeneratorResult
  | pcacSetup
  | modifiedPcacCalculation
  | formalQuantumPcacDivergenceMismatch
  | twoPhotonDecayCalculation
  | modifiedPcacDecayResult
  | allOrdersQualification
deriving DecidableEq, Repr

inductive ClaimId where
  | perturbativeSetup
  | formalIdentity
  | triangleCalculation
  | divergenceBridge
  | equationThirtyFormula
  | triangleAnomaly
  | prescriptionRequirements
  | prescriptionUniqueness
  | anomalyRemovalTradeoff
  | selectedPrescription
  | renormalizationSetup
  | divergenceRenormalization
  | vertexRenormalization
  | renormalizationResult
  | neutrinoSetup
  | neutrinoCalculation
  | neutrinoDivergence
  | cancellationCalculation
  | cancellationResult
  | masslessSetup
  | masslessReduction
  | masslessAnomaly
  | anomalyCriterion
  | sharedCurrentAnomaly
  | generatorCalculation
  | generatorResult
  | pcacSetup
  | modifiedPcac
  | pcacDivergenceMismatch
  | decayCalculation
  | pcacDecayResult
  | allOrdersScope
deriving DecidableEq, Repr

inductive StepId where
  | statePerturbativeSetup
  | stateFormalIdentity
  | supplyTriangleCalculation
  | stateDivergenceBridge
  | deriveEquationThirtyFormula
  | deriveTriangleAnomaly
  | statePrescriptionRequirements
  | supplyPrescriptionUniqueness
  | supplyAnomalyRemovalTradeoff
  | deriveSelectedPrescription
  | stateRenormalizationSetup
  | supplyDivergenceRenormalization
  | supplyVertexRenormalization
  | deriveRenormalizationResult
  | stateNeutrinoSetup
  | supplyNeutrinoCalculation
  | deriveNeutrinoDivergence
  | supplyCancellationCalculation
  | deriveCancellationResult
  | stateMasslessSetup
  | supplyMasslessReduction
  | deriveMasslessAnomaly
  | stateAnomalyCriterion
  | deriveSharedCurrentAnomaly
  | supplyGeneratorCalculation
  | deriveGeneratorResult
  | statePcacSetup
  | supplyModifiedPcac
  | derivePcacDivergenceMismatch
  | supplyDecayCalculation
  | derivePcacDecayResult
  | retainAllOrdersScope
deriving DecidableEq, Repr

inductive RouteId where
  | triangleWardIdentity
  | prescriptionUniqueness
  | axialVertexRenormalization
  | neutrinoScattering
  | masslessSymmetry
  | modifiedPcac
deriving DecidableEq, Repr

inductive RouteKind where
  | perturbativeTriangleObstruction
  | physicalPrescriptionSelection
  | anomalousRenormalization
  | localCurrentCurrentConsequence
  | symmetryCurrentMismatch
  | modifiedTwoPhotonLowEnergyRelation
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. L. Adler, Axial-Vector Vertex in Spinor Electrodynamics, Physical Review 177 (1969) 2426-2438"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal p. " ++ toString page) description relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal " ++ pages) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .perturbativeSetup .perturbativeSetup .setupPremise
      [journalPage 2426
        "spinor electrodynamics treated within perturbation theory"],
    paperClaim .formalIdentity .formalIdentityCalculation .intermediate
      [pageRange "pp. 2426-2427, eqs. (4)-(7)"
        "external-line vertices obey the formal divergence and axial Ward identity, unlike the later closed loop"
        .reconstructedStep],
    paperClaim .triangleCalculation .triangleLoopCalculation .intermediate
      [pageRange "pp. 2427-2429, eqs. (12)-(22)"
        "the distinct closed triangle loop is linearly divergent and the vector-gauge-invariant evaluation produces the equation-(22) surface term"
        .reconstructedStep],
    paperClaim .divergenceBridge .triangleDivergenceBridge .setupPremise
      [pageRange "pp. 2429-2430, eqs. (22), (30), and (32)"
        "retain equations (21)-(22), (30), and (32) as selected value formulas and interpret the regulator calculation as modified current divergence and failed Ward identity"],
    paperClaim .equationThirtyFormula .equationThirtyFormula .intermediate
      [journalPage 2430
        "project equation (30), retaining the mass term and epsilon-contracted normal-ordered field-strength product"
        .reconstructedStep],
    paperClaim .triangleAnomaly .establishedTriangleAnomaly .mainConclusion
      [journalPage 2430
        "the axial-current divergence contains a well-defined extra term absent from formal equation-of-motion manipulation while retaining the selected Ward-formula package"],

    paperClaim .prescriptionRequirements .prescriptionRequirements
      .setupPremise
      [pageRange "pp. 2434-2435, Appendix A"
        "real-photon angular momentum and heavy-fermion decoupling are the two additional restrictions that force the vector-gauge-invariant value"],
    paperClaim .prescriptionUniqueness
      .prescriptionUniquenessCalculation .intermediate
      [journalPage 2435
        "the physical restrictions select the regulator value uniquely"
        .reconstructedStep],
    paperClaim .anomalyRemovalTradeoff .anomalyRemovalTradeoff .intermediate
      [journalPage 2435
        "the choice eliminating the anomaly violates the physical restrictions"],
    paperClaim .selectedPrescription .establishedPrescriptionUniqueness
      .mainConclusion
      [journalPage 2435
        "the anomalous vector-gauge-invariant triangle prescription cannot be physically redefined away"],

    paperClaim .renormalizationSetup .renormalizationSetup .setupPremise
      [pageRange "pp. 2430-2431, eqs. (37)-(39)"
        "the extra-term insertion is logarithmically divergent"],
    paperClaim .divergenceRenormalization
      .divergenceRenormalizationCalculation .intermediate
      [journalPage 2431
        "constant pseudoscalar counterterms cannot absorb the momentum-dependent divergence"
        .reconstructedStep],
    paperClaim .vertexRenormalization .vertexRenormalizationCalculation
      .intermediate
      [pageRange "pp. 2431-2432, eqs. (40)-(41)"
        "external-line wave-function renormalization alone does not make the axial vertex finite"
        .reconstructedStep],
    paperClaim .renormalizationResult .renormalizationResult .mainConclusion
      [journalPage 2432
        "the axial vertex retains a fourth-order logarithmic divergence"],

    paperClaim .neutrinoSetup .neutrinoScatteringSetup .setupPremise
      [pageRange "pp. 2432-2433, eqs. (42)-(46)"
        "local current-current description of elastic neutrino-lepton scattering"],
    paperClaim .neutrinoCalculation .neutrinoScatteringLoopCalculation
      .intermediate
      [journalPage 2432
        "the charged-lepton axial current couples to the triangle loop"
        .reconstructedStep],
    paperClaim .neutrinoDivergence .neutrinoScatteringDivergence
      .mainConclusion
      [journalPage 2432
        "radiative corrections diverge at fourth and higher order"],
    paperClaim .cancellationCalculation
      .leptonDifferenceCancellationCalculation .intermediate
      [journalPage 2433
        "muon and electron anomaly terms cancel in the modified current difference"
        .reconstructedStep],
    paperClaim .cancellationResult .anomalyCancellationResult .mainConclusion
      [journalPage 2433
        "the modified local process has finite radiative corrections to all orders"],

    paperClaim .masslessSetup .masslessSymmetrySetup .setupPremise
      [pageRange "pp. 2433-2434, eqs. (50)-(56)"
        "massless electrodynamics is gamma-five invariant and formally has the associated conserved current"],
    paperClaim .masslessReduction .masslessReductionCalculation .intermediate
      [journalPage 2434
        "set the mass to zero in the anomalous divergence equation"
        .reconstructedStep],
    paperClaim .masslessAnomaly .masslessAnomalyResult .mainConclusion
      [journalPage 2434
        "gamma-five invariance coexists with nonconservation of the axial current"],
    paperClaim .anomalyCriterion .anomalyIdentification .setupPremise
      [pageRange "pp. 2426 and 2434"
        "identify the perturbative obstruction as the anomalous axial-current behavior"],
    paperClaim .sharedCurrentAnomaly .sharedQuantumCurrentAnomaly
      .mainConclusion
      [journalPage 2434
        "classical conservation and quantum nonconservation establish the selected current anomaly"],
    paperClaim .generatorCalculation .modifiedGeneratorCalculation
      .intermediate
      [journalPage 2434
        "subtract the gauge-field term to construct a conserved generator"
        .reconstructedStep],
    paperClaim .generatorResult .modifiedGeneratorResult .mainConclusion
      [journalPage 2434
        "a gauge-invariant conserved gamma-five generator remains although the current is not conserved"],

    paperClaim .pcacSetup .pcacSetup .setupPremise
      [pageRange "pp. 2435-2436, Appendix B"
        "retain the conventional sigma-model operator PCAC equation (A11) and the Bell-Jackiw paradox"],
    paperClaim .modifiedPcac .modifiedPcacCalculation .intermediate
      [pageRange "pp. 2436-2437, eqs. (A22)-(A24)"
        "replace equation (A11) by the anomaly-modified divergence equation (A22)"
        .reconstructedStep],
    paperClaim .pcacDivergenceMismatch
      .formalQuantumPcacDivergenceMismatch .mainConclusion
      [journalPage 2437
        "equation (A22) replaces the formal equation-(A11) divergence with a genuinely different anomaly-corrected quantum value"],
    paperClaim .decayCalculation .twoPhotonDecayCalculation .intermediate
      [journalPage 2437
        "use the modified equation and smooth extrapolation for neutral-pion two-photon decay"
        .reconstructedStep],
    paperClaim .pcacDecayResult .modifiedPcacDecayResult .mainConclusion
      [journalPage 2437
        "the modified PCAC prediction gives a neutral-pion decay rate in reasonable agreement with experiment"],
    paperClaim .allOrdersScope .allOrdersQualification .mainConclusion
      [journalPage 2434
        "note added in proof: the anomalous divergence equation is claimed exact to all electromagnetic orders"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePerturbativeSetup, premises := [],
      conclusion := .perturbativeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateFormalIdentity, premises := [],
      conclusion := .formalIdentity, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyTriangleCalculation, premises := [],
      conclusion := .triangleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateDivergenceBridge,
      premises := [],
      conclusion := .divergenceBridge, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveEquationThirtyFormula,
      premises := [.perturbativeSetup, .triangleCalculation,
        .divergenceBridge],
      conclusion := .equationThirtyFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTriangleAnomaly,
      premises := [.perturbativeSetup, .formalIdentity,
        .triangleCalculation, .divergenceBridge, .equationThirtyFormula],
      conclusion := .triangleAnomaly, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePrescriptionRequirements,
      premises := [],
      conclusion := .prescriptionRequirements, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPrescriptionUniqueness,
      premises := [],
      conclusion := .prescriptionUniqueness, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyAnomalyRemovalTradeoff,
      premises := [],
      conclusion := .anomalyRemovalTradeoff, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveSelectedPrescription,
      premises := [.triangleCalculation, .prescriptionRequirements,
        .prescriptionUniqueness, .anomalyRemovalTradeoff],
      conclusion := .selectedPrescription,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRenormalizationSetup, premises := [],
      conclusion := .renormalizationSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyDivergenceRenormalization,
      premises := [],
      conclusion := .divergenceRenormalization, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyVertexRenormalization,
      premises := [],
      conclusion := .vertexRenormalization, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRenormalizationResult,
      premises := [.triangleAnomaly, .renormalizationSetup,
        .divergenceRenormalization, .vertexRenormalization],
      conclusion := .renormalizationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateNeutrinoSetup, premises := [],
      conclusion := .neutrinoSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNeutrinoCalculation,
      premises := [],
      conclusion := .neutrinoCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNeutrinoDivergence,
      premises := [.triangleAnomaly, .neutrinoSetup,
        .neutrinoCalculation],
      conclusion := .neutrinoDivergence,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCancellationCalculation,
      premises := [],
      conclusion := .cancellationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCancellationResult,
      premises := [.cancellationCalculation],
      conclusion := .cancellationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMasslessSetup, premises := [],
      conclusion := .masslessSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMasslessReduction,
      premises := [],
      conclusion := .masslessReduction, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMasslessAnomaly,
      premises := [.triangleAnomaly, .masslessSetup, .masslessReduction],
      conclusion := .masslessAnomaly, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateAnomalyCriterion, premises := [],
      conclusion := .anomalyCriterion, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveSharedCurrentAnomaly,
      premises := [.masslessAnomaly, .anomalyCriterion],
      conclusion := .sharedCurrentAnomaly,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyGeneratorCalculation, premises := [],
      conclusion := .generatorCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGeneratorResult,
      premises := [.masslessAnomaly, .generatorCalculation],
      conclusion := .generatorResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePcacSetup, premises := [],
      conclusion := .pcacSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyModifiedPcac,
      premises := [],
      conclusion := .modifiedPcac, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePcacDivergenceMismatch,
      premises := [.triangleAnomaly, .pcacSetup, .modifiedPcac],
      conclusion := .pcacDivergenceMismatch,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyDecayCalculation, premises := [],
      conclusion := .decayCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .derivePcacDecayResult,
      premises := [.triangleAnomaly, .pcacSetup, .modifiedPcac,
        .decayCalculation],
      conclusion := .pcacDecayResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainAllOrdersScope, premises := [],
      conclusion := .allOrdersScope, inference := .introduce,
      justification := .authorExpectation }
  ]

def stepSources : StepId → List SourceRef
  | .statePerturbativeSetup =>
      [journalPage 2426 "declare perturbative spinor electrodynamics"]
  | .stateFormalIdentity =>
      [pageRange "pp. 2426-2427" "derive formal equations (4)-(7)"
        .reconstructedStep]
  | .supplyTriangleCalculation =>
      [pageRange "pp. 2427-2429" "evaluate the exceptional triangle loop"
        .reconstructedStep]
  | .stateDivergenceBridge =>
      [pageRange "pp. 2429-2430" "interpret equations (22), (30), and (32)"]
  | .deriveEquationThirtyFormula =>
      [journalPage 2430
        "project the value-level mass and field-strength terms in equation (30)"
        .reconstructedStep]
  | .deriveTriangleAnomaly =>
      [journalPage 2430 "state the principal extra-term result"]
  | .statePrescriptionRequirements =>
      [journalPage 2435 "state the two physical uniqueness restrictions"]
  | .supplyPrescriptionUniqueness =>
      [journalPage 2435 "select the regulator prescription"]
  | .supplyAnomalyRemovalTradeoff =>
      [journalPage 2435 "exclude the anomaly-removing choice"]
  | .deriveSelectedPrescription =>
      [journalPage 2435 "conclude physical uniqueness"]
  | .stateRenormalizationSetup =>
      [journalPage 2431 "identify the logarithmically divergent insertion"]
  | .supplyDivergenceRenormalization =>
      [journalPage 2431 "compare the extra term with available counterterms"]
  | .supplyVertexRenormalization =>
      [pageRange "pp. 2431-2432" "derive equations (40)-(41)"]
  | .deriveRenormalizationResult =>
      [journalPage 2432 "state fourth-order vertex divergence"]
  | .stateNeutrinoSetup =>
      [journalPage 2432 "state the local current-current process"]
  | .supplyNeutrinoCalculation =>
      [journalPage 2432 "attach the axial triangle to the charged current"]
  | .deriveNeutrinoDivergence =>
      [journalPage 2432 "derive divergent fourth-order corrections"]
  | .supplyCancellationCalculation =>
      [journalPage 2433 "form the muon-electron current difference"]
  | .deriveCancellationResult =>
      [journalPage 2433 "apply the all-orders finiteness argument"]
  | .stateMasslessSetup =>
      [journalPage 2434 "specialize to massless electrodynamics"]
  | .supplyMasslessReduction =>
      [journalPage 2434 "insert zero mass into equation (30)"]
  | .deriveMasslessAnomaly =>
      [journalPage 2434 "conclude nonconservation despite invariance"]
  | .stateAnomalyCriterion =>
      [pageRange "pp. 2426 and 2434" "classify the obstruction as anomalous"]
  | .deriveSharedCurrentAnomaly =>
      [journalPage 2434 "form the current-level anomaly conclusion"]
  | .supplyGeneratorCalculation =>
      [journalPage 2434 "construct equations (58)-(60)"]
  | .deriveGeneratorResult =>
      [journalPage 2434 "retain the conserved gauge-invariant generator"]
  | .statePcacSetup =>
      [journalPage 2436 "state the sigma-model PCAC paradox"]
  | .supplyModifiedPcac =>
      [pageRange "pp. 2436-2437" "derive the modified PCAC equation"]
  | .derivePcacDivergenceMismatch =>
      [journalPage 2437
        "equation (A22) replaces the formal equation-(A11) divergence before the decay extrapolation"]
  | .supplyDecayCalculation =>
      [journalPage 2437 "estimate the neutral-pion two-photon rate"
        .reconstructedStep]
  | .derivePcacDecayResult =>
      [journalPage 2437 "compare the predicted rate with experiment"]
  | .retainAllOrdersScope =>
      [journalPage 2434 "record the note-added all-orders claim"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def triangleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .triangleWardIdentity, kind := .perturbativeTriangleObstruction,
    dependsOn := [],
    steps := [.statePerturbativeSetup, .stateFormalIdentity,
      .supplyTriangleCalculation, .stateDivergenceBridge,
      .deriveEquationThirtyFormula, .deriveTriangleAnomaly],
    outputs := [.triangleCalculation, .equationThirtyFormula,
      .triangleAnomaly] }

def prescriptionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .prescriptionUniqueness, kind := .physicalPrescriptionSelection,
    dependsOn := [.triangleWardIdentity],
    steps := [.statePrescriptionRequirements,
      .supplyPrescriptionUniqueness, .supplyAnomalyRemovalTradeoff,
      .deriveSelectedPrescription],
    outputs := [.selectedPrescription] }

def renormalizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .axialVertexRenormalization, kind := .anomalousRenormalization,
    dependsOn := [.triangleWardIdentity],
    steps := [.stateRenormalizationSetup,
      .supplyDivergenceRenormalization, .supplyVertexRenormalization,
      .deriveRenormalizationResult],
    outputs := [.renormalizationResult] }

def neutrinoRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .neutrinoScattering, kind := .localCurrentCurrentConsequence,
    dependsOn := [.triangleWardIdentity],
    steps := [.stateNeutrinoSetup, .supplyNeutrinoCalculation,
      .deriveNeutrinoDivergence, .supplyCancellationCalculation,
      .deriveCancellationResult],
    outputs := [.neutrinoDivergence, .cancellationResult] }

def masslessRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .masslessSymmetry, kind := .symmetryCurrentMismatch,
    dependsOn := [.triangleWardIdentity],
    steps := [.stateMasslessSetup, .supplyMasslessReduction,
      .deriveMasslessAnomaly, .stateAnomalyCriterion,
      .deriveSharedCurrentAnomaly, .supplyGeneratorCalculation,
      .deriveGeneratorResult],
    outputs := [.masslessAnomaly, .sharedCurrentAnomaly, .generatorResult] }

def pcacRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modifiedPcac, kind := .modifiedTwoPhotonLowEnergyRelation,
    dependsOn := [.triangleWardIdentity],
    steps := [.statePcacSetup, .supplyModifiedPcac,
      .derivePcacDivergenceMismatch,
      .supplyDecayCalculation, .derivePcacDecayResult,
      .retainAllOrdersScope],
    outputs := [.pcacDivergenceMismatch, .pcacDecayResult, .allOrdersScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [triangleRoute, prescriptionRoute, renormalizationRoute,
    neutrinoRoute, masslessRoute, pcacRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Adler axial-vector anomaly (1969)"
    sources :=
      [originalPaper "complete original article, journal pp. 2426-2438"
        "all formalized routes" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .triangleAnomaly }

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
    triangleRoute.dependsOn = [] ∧
      prescriptionRoute.dependsOn = [.triangleWardIdentity] ∧
      renormalizationRoute.dependsOn = [.triangleWardIdentity] ∧
      neutrinoRoute.dependsOn = [.triangleWardIdentity] ∧
      masslessRoute.dependsOn = [.triangleWardIdentity] ∧
      pcacRoute.dependsOn = [.triangleWardIdentity] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds triangleRoute = [] ∧
      routedArgument.routeDependencyIds prescriptionRoute =
        [.triangleWardIdentity] ∧
      routedArgument.routeDependencyIds renormalizationRoute =
        [.triangleWardIdentity] ∧
      routedArgument.routeDependencyIds neutrinoRoute =
        [.triangleWardIdentity] ∧
      routedArgument.routeDependencyIds masslessRoute =
        [.triangleWardIdentity] ∧
      routedArgument.routeDependencyIds pcacRoute =
        [.triangleWardIdentity] := by
  native_decide

theorem routes_expose_exact_outputs :
    triangleRoute.outputs =
        [.triangleCalculation, .equationThirtyFormula, .triangleAnomaly] ∧
      prescriptionRoute.outputs = [.selectedPrescription] ∧
      renormalizationRoute.outputs = [.renormalizationResult] ∧
      neutrinoRoute.outputs =
        [.neutrinoDivergence, .cancellationResult] ∧
      masslessRoute.outputs =
        [.masslessAnomaly, .sharedCurrentAnomaly, .generatorResult] ∧
      pcacRoute.outputs =
        [.pcacDivergenceMismatch, .pcacDecayResult, .allOrdersScope] := by
  native_decide

-- Implication-valued calculations are paper inputs. Result steps apply
-- those contracts to exact semantic premises; route certificates only
-- establish availability of predecessor outputs.
theorem triangle_and_prescription_source_inputs_are_premise_free :
    argument.stepRule? .statePerturbativeSetup =
        some ([], .perturbativeSetup) ∧
      argument.stepRule? .stateFormalIdentity =
        some ([], .formalIdentity) ∧
      argument.stepRule? .supplyTriangleCalculation =
        some ([], .triangleCalculation) ∧
      argument.stepRule? .stateDivergenceBridge =
        some ([], .divergenceBridge) ∧
      argument.stepRule? .statePrescriptionRequirements =
        some ([], .prescriptionRequirements) ∧
      argument.stepRule? .supplyPrescriptionUniqueness =
        some ([], .prescriptionUniqueness) ∧
      argument.stepRule? .supplyAnomalyRemovalTradeoff =
        some ([], .anomalyRemovalTradeoff) := by
  native_decide

theorem renormalization_and_neutrino_source_inputs_are_premise_free :
    argument.stepRule? .stateRenormalizationSetup =
        some ([], .renormalizationSetup) ∧
      argument.stepRule? .supplyDivergenceRenormalization =
        some ([], .divergenceRenormalization) ∧
      argument.stepRule? .supplyVertexRenormalization =
        some ([], .vertexRenormalization) ∧
      argument.stepRule? .stateNeutrinoSetup =
        some ([], .neutrinoSetup) ∧
      argument.stepRule? .supplyNeutrinoCalculation =
        some ([], .neutrinoCalculation) ∧
      argument.stepRule? .supplyCancellationCalculation =
        some ([], .cancellationCalculation) := by
  native_decide

theorem massless_and_pcac_source_inputs_are_premise_free :
    argument.stepRule? .stateMasslessSetup =
        some ([], .masslessSetup) ∧
      argument.stepRule? .supplyMasslessReduction =
        some ([], .masslessReduction) ∧
      argument.stepRule? .stateAnomalyCriterion =
        some ([], .anomalyCriterion) ∧
      argument.stepRule? .supplyGeneratorCalculation =
        some ([], .generatorCalculation) ∧
      argument.stepRule? .statePcacSetup =
        some ([], .pcacSetup) ∧
      argument.stepRule? .supplyModifiedPcac =
        some ([], .modifiedPcac) ∧
      argument.stepRule? .supplyDecayCalculation =
        some ([], .decayCalculation) ∧
      argument.stepRule? .retainAllOrdersScope =
        some ([], .allOrdersScope) := by
  native_decide

theorem triangle_and_prescription_results_apply_exact_semantic_inputs :
    argument.stepRule? .deriveEquationThirtyFormula =
        some ([.perturbativeSetup, .triangleCalculation,
          .divergenceBridge], .equationThirtyFormula) ∧
      argument.stepRule? .deriveTriangleAnomaly =
        some ([.perturbativeSetup, .formalIdentity,
          .triangleCalculation, .divergenceBridge, .equationThirtyFormula],
          .triangleAnomaly) ∧
      argument.stepRule? .deriveSelectedPrescription =
        some ([.triangleCalculation, .prescriptionRequirements,
          .prescriptionUniqueness, .anomalyRemovalTradeoff],
          .selectedPrescription) := by
  native_decide

theorem renormalization_and_neutrino_results_apply_exact_semantic_inputs :
    argument.stepRule? .deriveRenormalizationResult =
        some ([.triangleAnomaly, .renormalizationSetup,
          .divergenceRenormalization, .vertexRenormalization],
          .renormalizationResult) ∧
      argument.stepRule? .deriveNeutrinoDivergence =
        some ([.triangleAnomaly, .neutrinoSetup,
          .neutrinoCalculation], .neutrinoDivergence) ∧
      argument.stepRule? .deriveCancellationResult =
        some ([.cancellationCalculation], .cancellationResult) := by
  native_decide

theorem massless_and_pcac_results_apply_exact_semantic_inputs :
    argument.stepRule? .deriveMasslessAnomaly =
        some ([.triangleAnomaly, .masslessSetup, .masslessReduction],
          .masslessAnomaly) ∧
      argument.stepRule? .deriveSharedCurrentAnomaly =
        some ([.masslessAnomaly, .anomalyCriterion],
          .sharedCurrentAnomaly) ∧
      argument.stepRule? .deriveGeneratorResult =
        some ([.masslessAnomaly, .generatorCalculation],
          .generatorResult) ∧
      argument.stepRule? .derivePcacDivergenceMismatch =
        some ([.triangleAnomaly, .pcacSetup, .modifiedPcac],
          .pcacDivergenceMismatch) ∧
      argument.stepRule? .derivePcacDecayResult =
        some ([.triangleAnomaly, .pcacSetup, .modifiedPcac,
          .decayCalculation], .pcacDecayResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveSelectedPrescription =
        some ([.triangleCalculation, .prescriptionRequirements,
          .prescriptionUniqueness, .anomalyRemovalTradeoff],
          .selectedPrescription) ∧
      argument.stepRule? .deriveRenormalizationResult =
        some ([.triangleAnomaly, .renormalizationSetup,
          .divergenceRenormalization, .vertexRenormalization],
          .renormalizationResult) ∧
      argument.stepRule? .deriveNeutrinoDivergence =
        some ([.triangleAnomaly, .neutrinoSetup,
          .neutrinoCalculation], .neutrinoDivergence) ∧
      argument.stepRule? .deriveMasslessAnomaly =
        some ([.triangleAnomaly, .masslessSetup, .masslessReduction],
          .masslessAnomaly) ∧
      argument.stepRule? .derivePcacDivergenceMismatch =
        some ([.triangleAnomaly, .pcacSetup, .modifiedPcac],
          .pcacDivergenceMismatch) ∧
      argument.stepRule? .derivePcacDecayResult =
        some ([.triangleAnomaly, .pcacSetup, .modifiedPcac,
          .decayCalculation], .pcacDecayResult) := by
  native_decide

theorem triangle_result_retains_equation_thirty_formula :
    argument.ClaimReliesOnStep
      .triangleAnomaly .deriveEquationThirtyFormula := by
  decide

theorem triangle_result_retains_paper_derivation_status :
    argument.ClaimReliesOnJustification
      .triangleAnomaly .paperDerivation := by
  decide

theorem prescription_selection_retains_physical_requirements :
    argument.ClaimReliesOnJustification
      .selectedPrescription .physicalPrinciple := by
  decide

theorem decay_prediction_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .pcacDecayResult .controlledApproximation := by
  decide

theorem pcac_divergence_mismatch_is_independent_of_decay_approximation :
    argument.ClaimIndependentOfJustification
      .pcacDivergenceMismatch .controlledApproximation := by
  decide

theorem pcac_divergence_mismatch_is_independent_of_decay_calculation :
    argument.ClaimIndependentOfStep
      .pcacDivergenceMismatch .supplyDecayCalculation := by
  decide

theorem all_orders_statement_retains_author_expectation_status :
    argument.ClaimReliesOnJustification
      .allOrdersScope .authorExpectation := by
  decide

end PhysicsLogic.Papers.Adler1969
