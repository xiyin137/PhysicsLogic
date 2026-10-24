import PhysicsLogic.Logic.Route

/-!
# Fermi-Pasta-Ulam 1955 Source Map

This auxiliary module records report order, provenance, and epistemic status.
The proposition-valued dynamics and numerical semantics are in
`PhysicsLogic.Papers.FermiPastaUlam1955`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FermiPastaUlam1955

open PhysicsLogic.Logic

inductive Atom where
  | selectedRunFamilySetup
  | runFamilyValidationPremises
  | validatedRunFamily
  | familyHamiltonianEnergyValidation
  | quadraticPureModeSetup
  | quadraticRunCalculation
  | modalEnergyFormulaCalculation
  | figureOneQuadraticRunParameters
  | printedFourierModalEnergyFormula
  | numericFirstModeOnePercentReturn
  | calibratedFirstModeOnePercentReturn
  | equipartitionInterpretationBridge
  | quadraticModalReturnResult
  | equationOneQuadraticChainFormula
  | familyObservationCalculation
  | finiteMixingInterpretationBridge
  | finiteRunFamilyEvidence
  | figureNineKineticAverageDisagreement
  | universalRapidEquipartitionRejected
  | scopeAssessment
  | qualifiedFiniteTimeConclusion
  | positiveMatrixSetup
  | perronDirectionInput
  | linearDirectionConclusion
  | quasiStateInterpretation
  | quasiStateConjecture
  | conewiseQuasiStateConjecture
deriving DecidableEq, Repr

inductive ClaimId where
  | familySetup
  | validationPremises
  | validatedFamily
  | hamiltonianValidation
  | quadraticSetup
  | quadraticCalculation
  | modalFormulaCalculation
  | figureOneParameters
  | modalEnergyFormula
  | numericFirstModeReturn
  | calibratedFirstModeReturn
  | equipartitionBridge
  | quadraticResult
  | quadraticEquation
  | familyCalculation
  | finiteMixingInterpretation
  | familyEvidence
  | figureNineKineticAverages
  | rapidEquipartitionRejected
  | scopeAssessment
  | qualifiedConclusion
  | positiveMatrixSetup
  | perronDirectionInput
  | linearDirectionConclusion
  | quasiStateInterpretation
  | quasiStateConjecture
  | conewiseQuasiStateConjecture
deriving DecidableEq, Repr

inductive StepId where
  | stateFamilySetup
  | stateValidationPremises
  | establishValidatedFamily
  | deriveHamiltonianValidation
  | stateQuadraticSetup
  | stateFigureOneParameters
  | supplyQuadraticCalculation
  | supplyModalFormulaCalculation
  | supplyEquipartitionBridge
  | deriveModalEnergyFormula
  | deriveNumericFirstModeReturn
  | deriveCalibratedFirstModeReturn
  | deriveQuadraticResult
  | deriveQuadraticEquation
  | supplyFamilyCalculation
  | supplyFiniteMixingInterpretation
  | deriveFamilyEvidence
  | deriveFigureNineKineticAverages
  | rejectUniversalRapidEquipartition
  | stateScopeAssessment
  | retainQualifiedConclusion
  | statePositiveMatrixSetup
  | supplyPerronDirectionInput
  | deriveLinearDirectionConclusion
  | supplyQuasiStateInterpretation
  | formulateQuasiStateConjecture
  | deriveConewiseQuasiStateProposal
deriving DecidableEq, Repr

inductive RouteId where
  | finiteChainAndValidation
  | quadraticNearReturn
  | finiteFamilyNonmixing
  | scope
  | positiveLinearComparison
  | quasiStateProposal
deriving DecidableEq, Repr

inductive RouteKind where
  | finiteWeaklyNonlinearNumericalExperiment
  | modalEnergyTransferAndNearReturn
  | crossCaseFiniteTimeEvidence
  | numericalAndAsymptoticLimitation
  | importedPositiveMatrixDirectionTheorem
  | conjecturalQuasiStateInterpretation
deriving DecidableEq, Repr

def originalReport
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. Fermi, J. Pasta, and S. Ulam, Studies of Non Linear Problems, Los Alamos report LA-1940 (May 1955)"
    locator :=
      "reprint p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def originalTypescript
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work := "E. Fermi, J. Pasta, and S. Ulam, Studies of Non Linear Problems, original LA-1940 typescript (May 1955), OSTI 4376203"
    locator := "original report p. " ++ toString page ++ ": " ++ description
    relation := relation }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .familySetup .selectedRunFamilySetup .setupPremise
      [originalReport 979
        "finite chain with fixed endpoints, nearest-neighbor forces, and weak quadratic, cubic, or broken-linear nonlinearity",
       originalReport 980
        "runs start from rest in one or a few low Fourier modes",
       originalReport 986
        "compare elapsed computation time with a characteristic linear period; the report gives an order of several hundred periods, not an exact universal threshold"],
    paperClaim .validationPremises .runFamilyValidationPremises
      .setupPremise
      [originalReport 981
        "motion is integrated in particle coordinates and periodically transformed to modal variables",
       originalReport 986
        "total-energy constancy checks and available linear controls support the calculation; linear problems were run only in some cases, within one percent or so",
       originalTypescript 6
        "identify calibrated linear and nonlinear energy readouts with the force-derived components under explicit coordinate and evaluation-error inputs; the report supplies no complete evaluation algorithm"
        .reconstructedStep],
    paperClaim .validatedFamily .validatedRunFamily .evidence
      [originalReport 986
        "the reported modal histories retain separately scoped conservation and available linear-mode checks, not a universal per-run control log"
        .reconstructedStep],
    paperClaim .hamiltonianValidation .familyHamiltonianEnergyValidation .intermediate
      [originalTypescript 4
        "the force primitives reconstruct unit-mass kinetic energy plus one potential contribution per bond"
        .reconstructedStep,
       originalTypescript 6
        "equation (5b) omits nonlinear potential; a controlled component evaluation must retain that correction"
        .reconstructedStep,
       originalTypescript 9
        "the total-energy check controls the Hamiltonian of recorded states only with explicit evaluation errors at both endpoints; it is not a continuous-trajectory error theorem"
        .reconstructedStep],

    paperClaim .quadraticSetup .quadraticPureModeSetup .setupPremise
      [originalReport 981
        "select the quadratic-force run beginning from a single sine wave"],
    paperClaim .quadraticCalculation .quadraticRunCalculation .intermediate
      [originalReport 981
        "modes two and three initially gain energy, later only a few modes exchange energy, and mode one returns within one percent"
        .reconstructedStep,
       originalReport 982
        "Figure 1 records the first five modal energies over roughly thirty thousand computation cycles"],
    paperClaim .modalFormulaCalculation .modalEnergyFormulaCalculation
      .intermediate
      [originalReport 980
        "calculate equation (4), original energies (5a)/(5b), repeated as (5a) in this reprint, and the stated omitted nonlinear potential correction"
        .reconstructedStep,
       originalReport 981
        "identify return within one percent with the actual initial and final first-mode energy values"
        .reconstructedStep],
    paperClaim .figureOneParameters .figureOneQuadraticRunParameters
      .setupPremise
      [originalReport 982
        "Figure 1 specifies N = 32, alpha = 1/4, (delta-t)^2 = 1/8, about 30,000 computation cycles, five plotted modes, and higher-mode energies below 20",
       originalReport 987
        "the abscissa uses computational cycles delta-t, while the figure captions give delta-t squared because it enters the acceleration computation"],
    paperClaim .modalEnergyFormula .printedFourierModalEnergyFormula
      .intermediate
      [originalReport 980
        "equation (4) is the discrete sine transform; the particle and mode energies are (5a)/(5b) in LA-1940, with (5a) repeated in this reprint",
       originalReport 980
        "nonlinear-force contributions to potential energy are omitted and amount to at most a few percent"],
    paperClaim .numericFirstModeReturn .numericFirstModeOnePercentReturn
      .mainConclusion
      [originalReport 981
        "the first mode returns to within one percent of its original energy",
       originalReport 986
        "total-energy checks and the selected suite of available linear controls support the modal calculation"],
    paperClaim .calibratedFirstModeReturn .calibratedFirstModeOnePercentReturn
      .mainConclusion
      [originalReport 980
        "retain an explicit positive conversion between the printed modal-energy convention and the energy accounting; the raw sine sum alone supplies no normalization"
        .reconstructedStep,
       originalReport 981
        "a common positive calibration preserves the relative first-mode-energy return within one percent, without transferring an unconverted absolute bound"
        .reconstructedStep],
    paperClaim .equipartitionBridge .equipartitionInterpretationBridge
      .setupPremise
      [originalReport 981
        "a strict concentration bound on computed modal energies excludes equal sharing within the declared finite observation tolerance"
        .reconstructedStep],
    paperClaim .quadraticResult .quadraticModalReturnResult .mainConclusion
      [originalReport 981
        "the quadratic run exhibits few-mode exchange and a first-mode-energy return within one percent, supporting the report's almost-periodic assessment rather than progressive equipartition"],
    paperClaim .quadraticEquation .equationOneQuadraticChainFormula
      .intermediate
      [originalReport 979
        "retain equation (1), the fixed-endpoint quadratic nearest-neighbor chain law used by the selected run"],

    paperClaim .familyCalculation .familyObservationCalculation
      .intermediate
      [originalReport 981
        "all computed problems share exchange among only a few modes",
       originalReport 984
        "quadratic, cubic, and broken-linear figures display the reported finite-time behavior",
       originalReport 986
        "Figure 9 separately averages kinetic energies for the Figure 6 broken-linear case at mode indices 1, 3, 5, and 7"
        .reconstructedStep],
    paperClaim .finiteMixingInterpretation .finiteMixingInterpretationBridge
      .setupPremise
      [originalReport 981
        "the observed confinement is interpreted as failure of the anticipated rapid thermalization",
       originalReport 986
        "the authors assess the finite observations as not showing mixing, while the footnote distinguishes mixing from ergodicity"
        .reconstructedStep],
    paperClaim .familyEvidence .finiteRunFamilyEvidence .evidence
      [originalReport 979
        "the abstract reports very little, if any, tendency toward equipartition",
       originalReport 986
        "the selected finite runs do not display equipartition or mixing"],
    paperClaim .figureNineKineticAverages .figureNineKineticAverageDisagreement
      .mainConclusion
      [originalReport 984
        "Figure 6 fixes the broken-linear run: reported effective N=16, without an inferred active-mode cardinality, squared step 2^-6, threshold 2^-5 + 2^-7 of the normalized amplitude, and outer slope increase 25 percent",
       originalReport 986
        "Figure 9 uses (1/nu) sum from i=1 to nu of T_(a_k)^i, k=1,3,5,7; separated finite kinetic averages are not total modal energies or an infinite-time theorem"
        .reconstructedStep],
    paperClaim .rapidEquipartitionRejected
      .universalRapidEquipartitionRejected .mainConclusion
      [originalReport 981
        "the common finite-run evidence contradicts the anticipated rapid sharing across all selected cases"
        .reconstructedStep],

    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalReport 979
        "the work is explicitly heuristic numerical study of equations without closed-form solutions",
       originalReport 981
        "the return is described as within one percent and the system as almost periodic",
       originalReport 986
        "ergodic behavior is distinguished from the stronger property of mixing"],
    paperClaim .qualifiedConclusion .qualifiedFiniteTimeConclusion
      .mainConclusion
      [originalReport 981
        "retain finite observed failure of equipartition without promoting it to exact or asymptotic impossibility"
        .reconstructedStep],

    paperClaim .positiveMatrixSetup .positiveMatrixSetup .setupPremise
      [originalReport 987
        "the comparison uses a finite matrix with strictly positive entries and initial vectors with strictly positive components"],
    paperClaim .perronDirectionInput .perronDirectionInput .setupPremise
      [originalReport 987
        "the Frobenius-Perron theorem is an imported mathematical result about directions of positive-matrix iterates"],
    paperClaim .linearDirectionConclusion .linearDirectionConclusion .intermediate
      [originalReport 987
        "normalized iterates converge to a positive eigenvector; uniqueness is of the normalized direction, not of arbitrarily scaled vectors"
        .reconstructedStep],
    paperClaim .quasiStateInterpretation .quasiStateInterpretation
      .setupPremise
      [originalReport 987
        "finite numerical behavior and the positive-matrix analogy motivate an approximately linear quadratic proposal; neither establishes its nonlinear conclusion"
        .reconstructedStep],
    paperClaim .quasiStateConjecture .quasiStateConjecture
      .interpretation
      [originalReport 987
        "one finite partition of initial directions is proposed to determine the limiting occupation fraction in every cone; all nonvanishing initial orbits are retained"],
    paperClaim .conewiseQuasiStateConjecture .conewiseQuasiStateConjecture .interpretation
      [originalReport 987
        "for each fixed cone the limiting occupation fraction exists and takes finitely many values; a uniform finite partition implies this, but the converse is not supplied"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFamilySetup, premises := [],
      conclusion := .familySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateValidationPremises, premises := [],
      conclusion := .validationPremises, inference := .introduce,
      justification := .controlledApproximation },
    { id := .establishValidatedFamily,
      premises := [.familySetup, .validationPremises],
      conclusion := .validatedFamily, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .deriveHamiltonianValidation,
      premises := [.validatedFamily], conclusion := .hamiltonianValidation,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateQuadraticSetup, premises := [],
      conclusion := .quadraticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateFigureOneParameters, premises := [],
      conclusion := .figureOneParameters, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyQuadraticCalculation,
      premises := [],
      conclusion := .quadraticCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyModalFormulaCalculation,
      premises := [],
      conclusion := .modalFormulaCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyEquipartitionBridge,
      premises := [],
      conclusion := .equipartitionBridge, inference := .introduce,
      justification := .logicalRule },
    { id := .deriveModalEnergyFormula,
      premises := [.quadraticSetup, .modalFormulaCalculation],
      conclusion := .modalEnergyFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveNumericFirstModeReturn,
      premises := [.validatedFamily, .quadraticSetup,
        .quadraticCalculation, .modalFormulaCalculation],
      conclusion := .numericFirstModeReturn,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCalibratedFirstModeReturn,
      premises := [.modalEnergyFormula, .numericFirstModeReturn],
      conclusion := .calibratedFirstModeReturn,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .deriveQuadraticResult,
      premises := [.validatedFamily, .quadraticSetup,
        .quadraticCalculation, .equipartitionBridge],
      conclusion := .quadraticResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveQuadraticEquation,
      premises := [.quadraticResult], conclusion := .quadraticEquation,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyFamilyCalculation,
      premises := [],
      conclusion := .familyCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyFiniteMixingInterpretation,
      premises := [], conclusion := .finiteMixingInterpretation,
      inference := .introduce, justification := .interpretiveInference },
    { id := .deriveFamilyEvidence,
      premises := [.familySetup, .validatedFamily, .familyCalculation,
        .finiteMixingInterpretation],
      conclusion := .familyEvidence, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .deriveFigureNineKineticAverages,
      premises := [.validatedFamily, .familyCalculation], conclusion := .figureNineKineticAverages,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .rejectUniversalRapidEquipartition,
      premises := [.familyEvidence],
      conclusion := .rapidEquipartitionRejected,
      inference := .obstruction, justification := .logicalRule },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.familyEvidence, .rapidEquipartitionRejected,
        .scopeAssessment],
      conclusion := .qualifiedConclusion, inference := .obstruction,
      justification := .openObligation },

    { id := .statePositiveMatrixSetup, premises := [],
      conclusion := .positiveMatrixSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyPerronDirectionInput, premises := [],
      conclusion := .perronDirectionInput, inference := .introduce,
      justification := .importedResult },
    { id := .deriveLinearDirectionConclusion,
      premises := [.positiveMatrixSetup, .perronDirectionInput],
      conclusion := .linearDirectionConclusion, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyQuasiStateInterpretation,
      premises := [],
      conclusion := .quasiStateInterpretation,
      inference := .introduce,
      justification := .conjecture },
    { id := .formulateQuasiStateConjecture,
      premises := [.qualifiedConclusion, .linearDirectionConclusion, .quasiStateInterpretation],
      conclusion := .quasiStateConjecture,
      inference := .interpretation,
      justification := .interpretiveInference },
    { id := .deriveConewiseQuasiStateProposal,
      premises := [.quasiStateConjecture],
      conclusion := .conewiseQuasiStateConjecture, inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateFamilySetup =>
      [originalReport 979
        "state the weakly nonlinear finite-chain experiments"
        .reconstructedStep]
  | .stateValidationPremises =>
      [originalReport 986
        "state the finite-difference, Fourier, energy, and linear-control checks"
        .reconstructedStep]
  | .establishValidatedFamily =>
      [originalReport 986
        "use the checks to retain the reported modal observables"
        .reconstructedStep]
  | .deriveHamiltonianValidation =>
      [originalTypescript 9
        "retain the force-derived Hamiltonian drift bound and both component evaluation errors from the qualified validation route"
        .reconstructedStep]
  | .stateQuadraticSetup =>
      [originalReport 981
        "select the pure first-mode quadratic run"
        .reconstructedStep]
  | .stateFigureOneParameters =>
      [originalReport 982
        "read Figure 1's particle count, quadratic coefficient, timestep, approximate cycle count, five displayed modes, and higher-mode bound"]
  | .supplyQuadraticCalculation =>
      [originalReport 981
        "read the sequential transfer, few-mode exchange, and first-mode-energy return within one percent"
        .reconstructedStep]
  | .supplyModalFormulaCalculation =>
      [originalReport 980
        "apply equation (4), both equation-(5a) displays, and the omitted nonlinear-potential qualification"
        .reconstructedStep]
  | .supplyEquipartitionBridge =>
      [originalReport 981
        "derive finite non-equipartition from a strict bound on the actual high-mode tail"
        .reconstructedStep]
  | .deriveModalEnergyFormula =>
      [originalReport 980
        "retain the selected sine transform, particle energy, modal energy, and nonlinear-potential correction"]
  | .deriveNumericFirstModeReturn =>
      [originalReport 981
        "apply the validated quadratic calculation to recover the numeric first-mode-energy one-percent inequality",
       originalReport 986
        "retain the separate total-energy and linear-control validations"]
  | .deriveCalibratedFirstModeReturn =>
      [originalReport 980
        "make the common modal-energy conversion explicit rather than inferring unit normalization from equation (4)"
        .reconstructedStep,
       originalReport 981
        "cancel the common positive conversion in the relative one-percent inequality"
        .reconstructedStep]
  | .deriveQuadraticResult =>
      [originalReport 981
        "combine the modal history and interpretation"
        .reconstructedStep]
  | .deriveQuadraticEquation =>
      [originalReport 979
        "retain the printed quadratic-chain equation from the checked result"]
  | .supplyFamilyCalculation =>
      [originalReport 981
        "compare the quadratic, cubic, and broken-linear runs"
        .reconstructedStep]
  | .supplyFiniteMixingInterpretation =>
      [originalReport 986
        "retain the finite mixing assessment separately from the energy calculation and from measure-theoretic mixing"
        .reconstructedStep]
  | .deriveFamilyEvidence =>
      [originalReport 986
        "retain finite-time nonmixing evidence across the selected cases"
        .reconstructedStep]
  | .deriveFigureNineKineticAverages =>
      [originalReport 986
        "retain the selected broken-linear kinetic-average cutoff, odd mode indices, and measured separation"
        .reconstructedStep]
  | .rejectUniversalRapidEquipartition =>
      [originalReport 979
        "contrast the observed runs with the anticipated rapid equipartition"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalReport 979
        "retain the heuristic numerical and finite-time status"
        .reconstructedStep]
  | .retainQualifiedConclusion =>
      [originalReport 981
        "do not replace almost periodic modal return by an exact recurrence theorem"
        .reconstructedStep]
  | .supplyQuasiStateInterpretation =>
      [originalReport 987
        "interpret the results through possible quasi-states"
        .reconstructedStep]
  | .formulateQuasiStateConjecture =>
      [originalReport 987
        "state the finite-class time-average proposal as a conjecture"
        .reconstructedStep]
  | .statePositiveMatrixSetup =>
      [originalReport 987 "select the strictly positive matrix and positive-vector comparison"]
  | .supplyPerronDirectionInput =>
      [originalReport 987 "retain the normalized-eigenray theorem as an imported mathematical input"]
  | .deriveLinearDirectionConclusion =>
      [originalReport 987 "apply that input only to the positive linear comparison" .reconstructedStep]
  | .deriveConewiseQuasiStateProposal =>
      [originalReport 987
        "take the finite image of the common class labels separately for each cone; do not reverse this implication"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def validationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteChainAndValidation,
    kind := .finiteWeaklyNonlinearNumericalExperiment,
    dependsOn := [],
    steps := [.stateFamilySetup, .stateValidationPremises,
      .establishValidatedFamily, .deriveHamiltonianValidation],
    outputs := [.familySetup, .validatedFamily, .hamiltonianValidation] }

def quadraticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quadraticNearReturn,
    kind := .modalEnergyTransferAndNearReturn,
    dependsOn := [.finiteChainAndValidation],
    steps := [.stateQuadraticSetup, .stateFigureOneParameters,
      .supplyQuadraticCalculation, .supplyModalFormulaCalculation,
      .supplyEquipartitionBridge, .deriveModalEnergyFormula,
      .deriveNumericFirstModeReturn, .deriveCalibratedFirstModeReturn, .deriveQuadraticResult,
      .deriveQuadraticEquation],
    outputs := [.figureOneParameters, .modalEnergyFormula,
      .numericFirstModeReturn, .calibratedFirstModeReturn, .quadraticResult, .quadraticEquation] }

def familyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteFamilyNonmixing,
    kind := .crossCaseFiniteTimeEvidence,
    dependsOn := [.finiteChainAndValidation],
    steps := [.supplyFamilyCalculation, .supplyFiniteMixingInterpretation,
      .deriveFamilyEvidence, .deriveFigureNineKineticAverages,
      .rejectUniversalRapidEquipartition],
    outputs := [.familyEvidence, .figureNineKineticAverages, .rapidEquipartitionRejected] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .numericalAndAsymptoticLimitation,
    dependsOn := [.finiteFamilyNonmixing],
    steps := [.stateScopeAssessment, .retainQualifiedConclusion],
    outputs := [.qualifiedConclusion] }

def linearComparisonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .positiveLinearComparison,
    kind := .importedPositiveMatrixDirectionTheorem,
    dependsOn := [],
    steps := [.statePositiveMatrixSetup, .supplyPerronDirectionInput, .deriveLinearDirectionConclusion],
    outputs := [.linearDirectionConclusion] }

def quasiStateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiStateProposal,
    kind := .conjecturalQuasiStateInterpretation,
    dependsOn := [.scope, .positiveLinearComparison],
    steps := [.supplyQuasiStateInterpretation,
      .formulateQuasiStateConjecture, .deriveConewiseQuasiStateProposal],
    outputs := [.quasiStateConjecture, .conewiseQuasiStateConjecture] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [validationRoute, quadraticRoute, familyRoute, scopeRoute,
    linearComparisonRoute, quasiStateRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Fermi-Pasta-Ulam finite nonlinear-chain experiment",
    sources :=
      [originalReport 979 "complete original report, reprint pp. 979-988"],
    claims := claims,
    steps := steps,
    mainConclusion := .qualifiedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    validationRoute.dependsOn = [] ∧
      quadraticRoute.dependsOn = [.finiteChainAndValidation] ∧
      familyRoute.dependsOn = [.finiteChainAndValidation] ∧
      scopeRoute.dependsOn = [.finiteFamilyNonmixing] ∧
      linearComparisonRoute.dependsOn = [] ∧
      quasiStateRoute.dependsOn = [.scope, .positiveLinearComparison] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds validationRoute = [] ∧
      routedArgument.routeDependencyIds quadraticRoute =
        [.finiteChainAndValidation] ∧
      routedArgument.routeDependencyIds familyRoute =
        [.finiteChainAndValidation] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.finiteFamilyNonmixing, .finiteChainAndValidation] ∧
      routedArgument.routeDependencyIds linearComparisonRoute = [] ∧
      routedArgument.routeDependencyIds quasiStateRoute =
        [.scope, .positiveLinearComparison, .finiteFamilyNonmixing,
          .finiteChainAndValidation] := by
  native_decide

theorem local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateFamilySetup =
        some ([], .familySetup) ∧
      argument.stepRule? .stateValidationPremises =
        some ([], .validationPremises) ∧
      argument.stepRule? .stateQuadraticSetup =
        some ([], .quadraticSetup) ∧
      argument.stepRule? .stateFigureOneParameters =
        some ([], .figureOneParameters) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

-- These implication-shaped calculations and interpretations are source
-- contracts; selected runs and certified outputs enter at result steps.
theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyQuadraticCalculation =
        some ([], .quadraticCalculation) ∧
      argument.stepRule? .supplyModalFormulaCalculation =
        some ([], .modalFormulaCalculation) ∧
      argument.stepRule? .supplyEquipartitionBridge =
        some ([], .equipartitionBridge) ∧
      argument.stepRule? .supplyFamilyCalculation =
        some ([], .familyCalculation) ∧
      argument.stepRule? .supplyFiniteMixingInterpretation =
        some ([], .finiteMixingInterpretation) ∧
      argument.stepRule? .supplyQuasiStateInterpretation =
        some ([], .quasiStateInterpretation) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .establishValidatedFamily =
        some ([.familySetup, .validationPremises],
          .validatedFamily) ∧
      argument.stepRule? .deriveQuadraticResult =
        some ([.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .equipartitionBridge],
          .quadraticResult) ∧
      argument.stepRule? .deriveModalEnergyFormula =
        some ([.quadraticSetup, .modalFormulaCalculation],
          .modalEnergyFormula) ∧
      argument.stepRule? .deriveNumericFirstModeReturn =
        some ([.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .modalFormulaCalculation],
          .numericFirstModeReturn) ∧
      argument.stepRule? .deriveCalibratedFirstModeReturn =
        some ([.modalEnergyFormula, .numericFirstModeReturn], .calibratedFirstModeReturn) ∧
      argument.stepRule? .deriveQuadraticEquation =
        some ([.quadraticResult], .quadraticEquation) ∧
      argument.stepRule? .deriveFamilyEvidence =
        some ([.familySetup, .validatedFamily, .familyCalculation,
          .finiteMixingInterpretation],
          .familyEvidence) ∧
      argument.stepRule? .deriveFigureNineKineticAverages =
        some ([.validatedFamily, .familyCalculation], .figureNineKineticAverages) ∧
      argument.stepRule? .rejectUniversalRapidEquipartition =
        some ([.familyEvidence], .rapidEquipartitionRejected) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.familyEvidence, .rapidEquipartitionRejected,
          .scopeAssessment], .qualifiedConclusion) ∧
      argument.stepRule? .formulateQuasiStateConjecture =
        some ([.qualifiedConclusion, .linearDirectionConclusion, .quasiStateInterpretation],
          .quasiStateConjecture) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .quadraticResult .establishValidatedFamily ∧
      argument.ClaimReliesOnStep
        .quadraticEquation .deriveQuadraticResult ∧
      argument.ClaimReliesOnStep
        .familyEvidence .establishValidatedFamily ∧
      argument.ClaimReliesOnStep
        .rapidEquipartitionRejected .deriveFamilyEvidence ∧
      argument.ClaimReliesOnStep
        .qualifiedConclusion .deriveFamilyEvidence ∧
      argument.ClaimReliesOnStep
        .qualifiedConclusion .rejectUniversalRapidEquipartition ∧
      argument.ClaimReliesOnStep
        .quasiStateConjecture .retainQualifiedConclusion := by
  native_decide

theorem finite_family_evidence_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .familyEvidence .controlledApproximation := by decide

theorem quadratic_route_exposes_equation_one_formula :
    quadraticRoute.outputs =
        [.figureOneParameters, .modalEnergyFormula,
          .numericFirstModeReturn, .calibratedFirstModeReturn, .quadraticResult, .quadraticEquation] ∧
      argument.stepRule? .deriveQuadraticEquation =
        some ([.quadraticResult], .quadraticEquation) ∧
      argument.ClaimReliesOnStep
        .quadraticEquation .deriveQuadraticResult := by
  native_decide

theorem quadratic_route_exposes_printed_fourier_energy_and_numeric_return :
    argument.stepRule? .deriveModalEnergyFormula =
        some ([.quadraticSetup, .modalFormulaCalculation],
          .modalEnergyFormula) ∧
      argument.stepRule? .deriveNumericFirstModeReturn =
        some ([.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .modalFormulaCalculation],
          .numericFirstModeReturn) ∧
      argument.ClaimReliesOnStep
        .numericFirstModeReturn .establishValidatedFamily := by
  native_decide

theorem numeric_first_mode_return_is_independent_of_equipartition_interpretation :
    argument.ClaimIndependentOfStep
      .numericFirstModeReturn .supplyEquipartitionBridge := by
  native_decide

theorem calibrated_return_uses_the_formula_and_return_without_mixing_or_quasi_states :
    argument.stepRule? .deriveCalibratedFirstModeReturn =
      some ([.modalEnergyFormula, .numericFirstModeReturn], .calibratedFirstModeReturn) ∧
    argument.ClaimIndependentOfStep .calibratedFirstModeReturn .supplyFiniteMixingInterpretation ∧
    argument.ClaimIndependentOfStep .calibratedFirstModeReturn .supplyQuasiStateInterpretation := by
  decide

theorem figure_nine_kinetic_average_test_is_independent_of_mixing_interpretation :
    argument.ClaimIndependentOfStep .figureNineKineticAverages .supplyFiniteMixingInterpretation ∧
      argument.ClaimIndependentOfStep .figureNineKineticAverages .supplyQuasiStateInterpretation ∧
      argument.ClaimReliesOnStep .figureNineKineticAverages .establishValidatedFamily := by
  decide

theorem qualified_conclusion_retains_open_scope_status :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .openObligation := by decide

theorem quasi_state_proposal_retains_conjecture_status :
    argument.ClaimReliesOnJustification
      .quasiStateConjecture .conjecture := by decide

theorem the_linear_comparison_is_independent_of_numerical_and_nonlinear_conjecture_inputs :
    linearComparisonRoute.dependsOn = [] ∧
      argument.ClaimIndependentOfStep .linearDirectionConclusion .establishValidatedFamily ∧
      argument.ClaimIndependentOfStep .linearDirectionConclusion .supplyQuasiStateInterpretation ∧
      argument.ClaimReliesOnJustification .linearDirectionConclusion .importedResult := by decide

theorem both_nonlinear_limit_proposals_retain_the_conjectural_bridge :
    argument.ClaimReliesOnStep .quasiStateConjecture .supplyQuasiStateInterpretation ∧
      argument.ClaimReliesOnStep .conewiseQuasiStateConjecture .supplyQuasiStateInterpretation ∧
      argument.ClaimReliesOnJustification .conewiseQuasiStateConjecture .conjecture ∧
      argument.stepRule? .deriveConewiseQuasiStateProposal =
        some ([.quasiStateConjecture], .conewiseQuasiStateConjecture) := by decide

end PhysicsLogic.Papers.FermiPastaUlam1955
