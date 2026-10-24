import PhysicsLogic.Logic.Route

/-!
# Metropolis et al. 1953 Source Map

This auxiliary module records paper order, provenance, and epistemic status.
The proposition-valued physics is in `PhysicsLogic.Papers.Metropolis1953`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Metropolis1953

open PhysicsLogic.Logic

inductive Atom where
  | finitePeriodicSetup
  | finitePeriodicCalculation
  | finitePeriodicResult
  | canonicalTargetSetup
  | canonicalReductionCalculation
  | canonicalTargetResult
  | naiveSamplingSetup
  | naiveSamplingCalculation
  | naiveSamplingAssessment
  | updateSetup
  | acceptanceCalculation
  | updateResult
  | balanceCalculation
  | accessibilityCalculation
  | balanceResult
  | equilibrationCalculation
  | ensembleInterpretation
  | canonicalSamplingResult
  | rigidSphereSetup
  | rigidSphereCalculation
  | rigidSphereResult
  | virialSetup
  | virialCalculation
  | virialSourceFormula
  | virialResult
  | numericalSetup
  | numericalCalculation
  | finiteEquationOfStateEvidence
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | finiteSetup
  | finiteCalculation
  | finiteResult
  | targetSetup
  | targetCalculation
  | targetResult
  | naiveSetup
  | naiveCalculation
  | naiveAssessment
  | updateSetup
  | acceptanceCalculation
  | updateResult
  | balanceCalculation
  | accessibilityCalculation
  | balanceResult
  | equilibrationCalculation
  | ensembleInterpretation
  | samplingResult
  | rigidSetup
  | rigidCalculation
  | rigidResult
  | virialSetup
  | virialCalculation
  | virialFormula
  | virialResult
  | numericalSetup
  | numericalCalculation
  | numericalEvidence
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateFiniteSetup
  | supplyFiniteCalculation
  | deriveFiniteResult
  | stateTargetSetup
  | supplyTargetCalculation
  | deriveTargetResult
  | stateNaiveSetup
  | supplyNaiveCalculation
  | assessNaiveMethod
  | stateUpdateSetup
  | supplyAcceptanceCalculation
  | deriveUpdateResult
  | supplyBalanceCalculation
  | supplyAccessibilityCalculation
  | deriveBalanceResult
  | supplyEquilibrationCalculation
  | supplyEnsembleInterpretation
  | deriveSamplingResult
  | stateRigidSetup
  | supplyRigidCalculation
  | deriveRigidResult
  | stateVirialSetup
  | supplyVirialCalculation
  | retainVirialSourceFormula
  | deriveVirialResult
  | stateNumericalSetup
  | supplyNumericalCalculation
  | deriveNumericalEvidence
  | stateScopeAssessment
  | retainQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | finitePeriodicModel
  | canonicalConfigurationTarget
  | modifiedImportanceUpdate
  | canonicalEquilibration
  | rigidSphereSpecialization
  | virialPressure
  | numericalEquationOfState
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | finitePeriodicIdealization
  | canonicalReduction
  | algorithmConstruction
  | asymptoticEquilibriumProof
  | hardCoreSpecialization
  | importedVirialCalculation
  | finiteNumericalEvidence
  | convergenceAndFiniteSizeLimitation
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller, and E. Teller, Equation of State Calculations by Fast Computing Machines, Journal of Chemical Physics 21 (1953) 1087-1092"
    locator :=
      "Journal of Chemical Physics p. " ++ toString page ++ ": " ++
        description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .finiteSetup .finitePeriodicSetup .setupPremise
      [originalPaper 1087
        "section II selects a finite periodic particle cell with classical two-body spherical interactions and rapidly falling potential"],
    paperClaim .finiteCalculation .finitePeriodicCalculation .intermediate
      [originalPaper 1087
        "the periodic construction reduces surface effects, represents one phase, and uses rapid falloff to justify the minimum periodic image contribution"
        .reconstructedStep],
    paperClaim .finiteResult .finitePeriodicResult .mainConclusion
      [originalPaper 1087
        "the minimum-image-qualified finite periodic cell is the model used for the subsequent equilibrium calculation"],

    paperClaim .targetSetup .canonicalTargetSetup .setupPremise
      [originalPaper 1088
        "equation (2) selects the canonical ensemble and velocity-independent forces"],
    paperClaim .targetCalculation .canonicalReductionCalculation .intermediate
      [originalPaper 1088
        "the momentum integrals separate, leaving the configuration-space integral; equation (2) retains the positive partition denominator, normalized Boltzmann density, and weighted observable numerator"
        .reconstructedStep],
    paperClaim .targetResult .canonicalTargetResult .mainConclusion
      [originalPaper 1088
        "the desired equilibrium average is represented by a Boltzmann-weighted configuration integral, with its equation-(2) numerator, positive denominator, and normalized physical configuration density"],

    paperClaim .naiveSetup .naiveSamplingSetup .setupPremise
      [originalPaper 1088
        "uniform random configurations with later Boltzmann weighting are considered"],
    paperClaim .naiveCalculation .naiveSamplingCalculation .intermediate
      [originalPaper 1088
        "the close-packing weight-concentration argument is applied to the canonical target"
        .reconstructedStep],
    paperClaim .naiveAssessment .naiveSamplingAssessment .evidence
      [originalPaper 1088
        "the naive scheme is declared impractical for close packing because most selected configurations have very low weight"],
    paperClaim .updateSetup .updateSetup .setupPremise
      [originalPaper 1088
        "particles are attempted successively with a positive-width symmetric random local proposal and periodic wraparound"],
    paperClaim .acceptanceCalculation .acceptanceCalculation .intermediate
      [originalPaper 1088
        "equations (3)-(4) branch on the sign of ΔE: lower-energy moves are accepted, higher-energy moves use the explicit exp(-ΔE/kT) probability, and rejected configurations are retained"
        .reconstructedStep],
    paperClaim .updateResult .updateResult .mainConclusion
      [originalPaper 1088
        "the modified algorithm retains the conditional downhill/uphill acceptance rules, the normalized equation-(2) canonical density, the explicit exp(-ΔE/kT) uphill probability, and the rejected-state counting rule"],

    paperClaim .balanceCalculation .balanceCalculation .intermediate
      [originalPaper 1089
        "equations (5)-(6) identify positive symmetric proposal probabilities, the accepted uphill transition P_rs exp(-ΔE/kT), the unsuppressed reverse downhill transition P_sr, and global p_r T_rs = p_s T_sr balance for every admissible pair"
        .reconstructedStep],
    paperClaim .accessibilityCalculation .accessibilityCalculation
      .intermediate
      [originalPaper 1089
        "every pair of admissible configurations is connected by the reflexive-transitive closure of strictly positive actual update-transition probabilities; the finite multi-step accessibility argument remains independent of balance"
        .reconstructedStep],
    paperClaim .balanceResult .balanceResult .intermediate
      [originalPaper 1089
        "the actual positive canonical directional fluxes satisfy p_r T_rs = p_s T_sr on connected pairs, global flux equality holds for every admissible pair, and independently established finite positive-transition paths connect every admissible configuration"],
    paperClaim .equilibrationCalculation .equilibrationCalculation
      .intermediate
      [originalPaper 1089
        "balance together with accessibility is used to conclude approach to the canonical distribution"
        .reconstructedStep],
    paperClaim .ensembleInterpretation .ensembleInterpretation .intermediate
      [originalPaper 1089
        "the limiting distribution is interpreted as canonical equilibrium sampling"],
    paperClaim .samplingResult .canonicalSamplingResult .mainConclusion
      [originalPaper 1089
        "the modified update asymptotically chooses configurations with canonical Boltzmann probability while retaining the original positive directional population-flux equality"],

    paperClaim .rigidSetup .rigidSphereSetup .setupPremise
      [originalPaper 1089
        "the rigid-sphere energy change is zero or infinite"],
    paperClaim .rigidCalculation .rigidSphereCalculation .intermediate
      [originalPaper 1089
        "overlapping proposals are rejected and nonoverlapping proposals are retained"
        .reconstructedStep],
    paperClaim .rigidResult .rigidSphereResult .mainConclusion
      [originalPaper 1089
        "the general acceptance game reduces to overlap rejection for rigid spheres"],

    paperClaim .virialSetup .virialSetup .setupPremise
      [originalPaper 1090
        "section III applies the Clausius virial theorem and selects the contact density"],
    paperClaim .virialCalculation .virialCalculation .intermediate
      [originalPaper 1090
        "equations (7)-(10) derive pressure from the surface contact density"
        .reconstructedStep],
    paperClaim .virialFormula .virialSourceFormula .intermediate
      [originalPaper 1089
        "Clausius virial identity and kinetic-energy relation, equation (7)",
       originalPaper 1090
        "contact force, internal virial, and pressure formulas, equations (8)-(10)"],
    paperClaim .virialResult .virialResult .mainConclusion
      [originalPaper 1090
        "estimating one contact-density quantity is sufficient to determine the rigid-sphere equation of state"],

    paperClaim .numericalSetup .numericalSetup .setupPremise
      [originalPaper 1091
        "the initial transient is discarded and finite cycles are accumulated for each density"],
    paperClaim .numericalCalculation .numericalCalculation .intermediate
      [originalPaper 1091
        "the radial distribution is extrapolated to contact and compared with free-volume and virial curves"
        .reconstructedStep],
    paperClaim .numericalEvidence .finiteEquationOfStateEvidence .evidence
      [originalPaper 1091
        "the finite MANIAC runs yield the reported pressure curve and roughly three-percent statistical error"],

    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper 1087
        "two-phase surface effects and statistical fluctuations may be sizable",
       originalPaper 1089
        "the proof explicitly does not specify how rapidly equilibrium is approached"],
    paperClaim .qualifiedConclusion .qualifiedConclusion .mainConclusion
      [originalPaper 1092
        "the reported finite-system equation-of-state evidence retains convergence and finite-size qualifications"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFiniteSetup, premises := [],
      conclusion := .finiteSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFiniteCalculation, premises := [],
      conclusion := .finiteCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFiniteResult,
      premises := [.finiteSetup, .finiteCalculation],
      conclusion := .finiteResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTargetSetup, premises := [],
      conclusion := .targetSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTargetCalculation, premises := [],
      conclusion := .targetCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTargetResult,
      premises := [.finiteResult, .targetSetup, .targetCalculation],
      conclusion := .targetResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateNaiveSetup, premises := [],
      conclusion := .naiveSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNaiveCalculation, premises := [],
      conclusion := .naiveCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .assessNaiveMethod,
      premises := [.targetResult, .naiveSetup, .naiveCalculation],
      conclusion := .naiveAssessment, inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .stateUpdateSetup, premises := [],
      conclusion := .updateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAcceptanceCalculation, premises := [],
      conclusion := .acceptanceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUpdateResult,
      premises := [.targetResult, .updateSetup, .acceptanceCalculation],
      conclusion := .updateResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyBalanceCalculation, premises := [],
      conclusion := .balanceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyAccessibilityCalculation, premises := [],
      conclusion := .accessibilityCalculation, inference := .computation,
      justification := .physicalPrinciple },
    { id := .deriveBalanceResult,
      premises := [.finiteResult, .updateResult, .balanceCalculation,
        .accessibilityCalculation],
      conclusion := .balanceResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyEquilibrationCalculation, premises := [],
      conclusion := .equilibrationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyEnsembleInterpretation, premises := [],
      conclusion := .ensembleInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSamplingResult,
      premises := [.targetResult, .balanceResult,
        .equilibrationCalculation, .ensembleInterpretation],
      conclusion := .samplingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRigidSetup, premises := [],
      conclusion := .rigidSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRigidCalculation, premises := [],
      conclusion := .rigidCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRigidResult,
      premises := [.updateResult, .rigidSetup, .rigidCalculation],
      conclusion := .rigidResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateVirialSetup, premises := [],
      conclusion := .virialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyVirialCalculation, premises := [],
      conclusion := .virialCalculation, inference := .computation,
      justification := .importedResult },
    { id := .retainVirialSourceFormula,
      premises := [.rigidResult, .virialSetup, .virialCalculation],
      conclusion := .virialFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVirialResult,
      premises := [.rigidResult, .virialSetup, .virialCalculation],
      conclusion := .virialResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateNumericalSetup, premises := [],
      conclusion := .numericalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNumericalCalculation, premises := [],
      conclusion := .numericalCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveNumericalEvidence,
      premises := [.samplingResult, .virialResult,
        .numericalSetup, .numericalCalculation],
      conclusion := .numericalEvidence, inference := .evidentialSupport,
      justification := .controlledApproximation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.samplingResult, .numericalEvidence, .scopeAssessment],
      conclusion := .qualifiedConclusion, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateFiniteSetup =>
      [originalPaper 1087 "select the finite periodic particle cell"
        .reconstructedStep]
  | .supplyFiniteCalculation =>
      [originalPaper 1087 "apply the periodic-cell idealization"
        .reconstructedStep]
  | .deriveFiniteResult =>
      [originalPaper 1087 "retain its one-phase scope"
        .reconstructedStep]
  | .stateTargetSetup =>
      [originalPaper 1088 "select the canonical average"
        .reconstructedStep]
  | .supplyTargetCalculation =>
      [originalPaper 1088 "separate the momentum integrals"
        .reconstructedStep]
  | .deriveTargetResult =>
      [originalPaper 1088 "obtain the configuration-space target"
        .reconstructedStep]
  | .stateNaiveSetup =>
      [originalPaper 1088 "state the naive weighted sampling scheme"
        .reconstructedStep]
  | .supplyNaiveCalculation =>
      [originalPaper 1088
        "apply the close-packing weight-concentration argument"
        .reconstructedStep]
  | .assessNaiveMethod =>
      [originalPaper 1088 "reject it for close-packed configurations"
        .reconstructedStep]
  | .stateUpdateSetup =>
      [originalPaper 1088
        "state the positive-window periodic successive displacement proposal"
        .reconstructedStep]
  | .supplyAcceptanceCalculation =>
      [originalPaper 1088 "apply equations (3)-(4)"
        .reconstructedStep]
  | .deriveUpdateResult =>
      [originalPaper 1088 "retain rejected configurations in averages"
        .reconstructedStep]
  | .supplyBalanceCalculation =>
      [originalPaper 1089 "compare forward and reverse ensemble flux"
        .reconstructedStep]
  | .supplyAccessibilityCalculation =>
      [originalPaper 1089
        "use finite-probability repeated displacements in the periodic cell"
        .reconstructedStep]
  | .deriveBalanceResult =>
      [originalPaper 1089 "combine balance and accessibility"
        .reconstructedStep]
  | .supplyEquilibrationCalculation =>
      [originalPaper 1089 "deduce approach to the canonical distribution"
        .reconstructedStep]
  | .supplyEnsembleInterpretation =>
      [originalPaper 1089 "interpret the limiting distribution"
        .reconstructedStep]
  | .deriveSamplingResult =>
      [originalPaper 1089 "establish canonical equilibrium sampling"
        .reconstructedStep]
  | .stateRigidSetup =>
      [originalPaper 1089 "specialize to zero-or-infinite hard-core energy"
        .reconstructedStep]
  | .supplyRigidCalculation =>
      [originalPaper 1089 "replace the acceptance game by overlap rejection"
        .reconstructedStep]
  | .deriveRigidResult =>
      [originalPaper 1089 "obtain the rigid-sphere update"
        .reconstructedStep]
  | .stateVirialSetup =>
      [originalPaper 1090 "select the virial/contact-density calculation"
        .reconstructedStep]
  | .supplyVirialCalculation =>
      [originalPaper 1090 "apply equations (7)-(10)"
        .reconstructedStep]
  | .retainVirialSourceFormula =>
      [originalPaper 1089
        "retain the Clausius identity before pressure extraction"
        .reconstructedStep,
       originalPaper 1090
        "retain the contact-force, internal-virial, and pressure equations"
        .reconstructedStep]
  | .deriveVirialResult =>
      [originalPaper 1090 "obtain the pressure equation"
        .reconstructedStep]
  | .stateNumericalSetup =>
      [originalPaper 1091 "discard transients and run finite cycles"
        .reconstructedStep]
  | .supplyNumericalCalculation =>
      [originalPaper 1091 "extrapolate the radial distribution and compare curves"
        .reconstructedStep]
  | .deriveNumericalEvidence =>
      [originalPaper 1091 "report the finite pressure curve and errors"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper 1089 "retain the unspecified convergence rate"
        .reconstructedStep]
  | .retainQualifiedConclusion =>
      [originalPaper 1092 "retain finite-size and numerical scope"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def finiteRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finitePeriodicModel,
    kind := .finitePeriodicIdealization,
    dependsOn := [],
    steps := [.stateFiniteSetup, .supplyFiniteCalculation,
      .deriveFiniteResult],
    outputs := [.finiteResult] }

def targetRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalConfigurationTarget,
    kind := .canonicalReduction,
    dependsOn := [.finitePeriodicModel],
    steps := [.stateTargetSetup, .supplyTargetCalculation,
      .deriveTargetResult],
    outputs := [.targetResult] }

def updateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modifiedImportanceUpdate,
    kind := .algorithmConstruction,
    dependsOn := [.canonicalConfigurationTarget],
    steps := [.stateNaiveSetup, .supplyNaiveCalculation,
      .assessNaiveMethod,
      .stateUpdateSetup, .supplyAcceptanceCalculation,
      .deriveUpdateResult],
    outputs := [.naiveAssessment, .updateResult] }

def equilibriumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalEquilibration,
    kind := .asymptoticEquilibriumProof,
    dependsOn := [.modifiedImportanceUpdate],
    steps := [.supplyBalanceCalculation,
      .supplyAccessibilityCalculation, .deriveBalanceResult,
      .supplyEquilibrationCalculation, .supplyEnsembleInterpretation,
      .deriveSamplingResult],
    outputs := [.samplingResult] }

def rigidRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rigidSphereSpecialization,
    kind := .hardCoreSpecialization,
    dependsOn := [.modifiedImportanceUpdate],
    steps := [.stateRigidSetup, .supplyRigidCalculation,
      .deriveRigidResult],
    outputs := [.rigidResult] }

def virialRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .virialPressure,
    kind := .importedVirialCalculation,
    dependsOn := [.rigidSphereSpecialization],
    steps := [.stateVirialSetup, .supplyVirialCalculation,
      .retainVirialSourceFormula, .deriveVirialResult],
    outputs := [.virialFormula, .virialResult] }

def numericalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .numericalEquationOfState,
    kind := .finiteNumericalEvidence,
    dependsOn := [.canonicalEquilibration, .virialPressure],
    steps := [.stateNumericalSetup, .supplyNumericalCalculation,
      .deriveNumericalEvidence],
    outputs := [.numericalEvidence] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope,
    kind := .convergenceAndFiniteSizeLimitation,
    dependsOn := [.numericalEquationOfState],
    steps := [.stateScopeAssessment, .retainQualifiedConclusion],
    outputs := [.qualifiedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [finiteRoute, targetRoute, updateRoute, equilibriumRoute,
    rigidRoute, virialRoute, numericalRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Metropolis et al.'s 1953 modified Monte Carlo argument"
    sources :=
      [originalPaper 1087 "complete original article, pp. 1087-1092"]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    finiteRoute.dependsOn = [] ∧
      targetRoute.dependsOn = [.finitePeriodicModel] ∧
      updateRoute.dependsOn = [.canonicalConfigurationTarget] ∧
      equilibriumRoute.dependsOn = [.modifiedImportanceUpdate] ∧
      rigidRoute.dependsOn = [.modifiedImportanceUpdate] ∧
      virialRoute.dependsOn = [.rigidSphereSpecialization] ∧
      numericalRoute.dependsOn =
        [.canonicalEquilibration, .virialPressure] ∧
      scopeRoute.dependsOn = [.numericalEquationOfState] := by
  decide

theorem local_setups_are_independent_hypotheses :
    argument.stepRule? .stateFiniteSetup =
        some ([], .finiteSetup) ∧
      argument.stepRule? .stateTargetSetup =
        some ([], .targetSetup) ∧
      argument.stepRule? .stateNaiveSetup =
        some ([], .naiveSetup) ∧
      argument.stepRule? .stateUpdateSetup =
        some ([], .updateSetup) ∧
      argument.stepRule? .stateRigidSetup =
        some ([], .rigidSetup) ∧
      argument.stepRule? .stateVirialSetup =
        some ([], .virialSetup) ∧
      argument.stepRule? .stateNumericalSetup =
        some ([], .numericalSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyFiniteCalculation =
        some ([], .finiteCalculation) ∧
      argument.stepRule? .supplyTargetCalculation =
        some ([], .targetCalculation) ∧
      argument.stepRule? .supplyNaiveCalculation =
        some ([], .naiveCalculation) ∧
      argument.stepRule? .supplyAcceptanceCalculation =
        some ([], .acceptanceCalculation) ∧
      argument.stepRule? .supplyBalanceCalculation =
        some ([], .balanceCalculation) ∧
      argument.stepRule? .supplyAccessibilityCalculation =
        some ([], .accessibilityCalculation) ∧
      argument.stepRule? .supplyEquilibrationCalculation =
        some ([], .equilibrationCalculation) ∧
      argument.stepRule? .supplyEnsembleInterpretation =
        some ([], .ensembleInterpretation) ∧
      argument.stepRule? .supplyRigidCalculation =
        some ([], .rigidCalculation) ∧
      argument.stepRule? .supplyVirialCalculation =
        some ([], .virialCalculation) ∧
      argument.stepRule? .supplyNumericalCalculation =
        some ([], .numericalCalculation) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveFiniteResult =
        some ([.finiteSetup, .finiteCalculation], .finiteResult) ∧
      argument.stepRule? .deriveTargetResult =
        some ([.finiteResult, .targetSetup, .targetCalculation],
          .targetResult) ∧
      argument.stepRule? .assessNaiveMethod =
        some ([.targetResult, .naiveSetup, .naiveCalculation],
          .naiveAssessment) ∧
      argument.stepRule? .deriveUpdateResult =
        some ([.targetResult, .updateSetup, .acceptanceCalculation],
          .updateResult) ∧
      argument.stepRule? .deriveBalanceResult =
        some ([.finiteResult, .updateResult, .balanceCalculation,
          .accessibilityCalculation], .balanceResult) ∧
      argument.stepRule? .deriveSamplingResult =
        some ([.targetResult, .balanceResult, .equilibrationCalculation,
          .ensembleInterpretation], .samplingResult) ∧
      argument.stepRule? .deriveRigidResult =
        some ([.updateResult, .rigidSetup, .rigidCalculation],
          .rigidResult) ∧
      argument.stepRule? .retainVirialSourceFormula =
        some ([.rigidResult, .virialSetup, .virialCalculation],
          .virialFormula) ∧
      argument.stepRule? .deriveVirialResult =
        some ([.rigidResult, .virialSetup, .virialCalculation],
          .virialResult) ∧
      argument.stepRule? .deriveNumericalEvidence =
        some ([.samplingResult, .virialResult, .numericalSetup,
          .numericalCalculation], .numericalEvidence) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.samplingResult, .numericalEvidence, .scopeAssessment],
          .qualifiedConclusion) := by
  decide

theorem virial_route_exposes_source_formula :
    virialRoute.outputs.contains .virialFormula = true ∧
      argument.stepRule? .retainVirialSourceFormula =
        some ([.rigidResult, .virialSetup, .virialCalculation],
          .virialFormula) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .targetResult .deriveFiniteResult ∧
      argument.ClaimReliesOnStep .updateResult .deriveTargetResult ∧
      argument.ClaimReliesOnStep .samplingResult .deriveFiniteResult ∧
      argument.ClaimReliesOnStep .samplingResult .deriveTargetResult ∧
      argument.ClaimReliesOnStep .samplingResult .deriveUpdateResult ∧
      argument.ClaimReliesOnStep .rigidResult .deriveUpdateResult ∧
      argument.ClaimReliesOnStep .virialResult .deriveRigidResult ∧
      argument.ClaimReliesOnStep
        .numericalEvidence .deriveSamplingResult ∧
      argument.ClaimReliesOnStep
        .numericalEvidence .deriveVirialResult ∧
      argument.ClaimReliesOnStep
        .qualifiedConclusion .deriveNumericalEvidence := by
  decide

theorem sampling_result_retains_paper_derivation :
    argument.ClaimReliesOnJustification
      .samplingResult .paperDerivation := by decide

theorem sampling_result_depends_on_target_and_update_routes :
    argument.ClaimReliesOnStep
        .samplingResult .deriveTargetResult ∧
      argument.ClaimReliesOnStep
        .samplingResult .deriveUpdateResult := by decide

theorem numerical_evidence_retains_controlled_status :
    argument.ClaimReliesOnJustification
      .numericalEvidence .controlledApproximation := by decide

theorem qualified_conclusion_retains_open_convergence_obligation :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .openObligation := by decide

theorem qualified_conclusion_retains_numerical_input :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .controlledApproximation := by decide

theorem qualified_conclusion_depends_on_sampling_and_numerical_evidence :
    argument.ClaimReliesOnStep
        .qualifiedConclusion .deriveSamplingResult ∧
      argument.ClaimReliesOnStep
        .qualifiedConclusion .deriveNumericalEvidence := by decide

end PhysicsLogic.Papers.Metropolis1953
